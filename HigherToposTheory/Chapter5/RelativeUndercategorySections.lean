module

public import HigherToposTheory.Chapter5.RelativeUndercategory
public import HigherToposTheory.Chapter2.FiberInitialSubcomplex
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter5.FixedSourceFactorization

import all HigherToposTheory.Chapter2.FiberInitialSections
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Sections of the relative undercategory

Let `E ⟶ B` be the relative undercategory of `a : B ⟶ X` and `e : B × T ⟶ X` over `p : X ⟶ S`, and
let `Γ` be the ∞-category of sections of `p` over `b : B ⟶ S`. The sections of `E ⟶ B` form the
pullback `Fun(B, T) ×_Γ Γ^{a/}`, and the fibre of `E` over a vertex `β` with image `s` in `S` is
`T ×_{X_s} (X_s)^{a(β)/}`.

## Main declarations

- `sectionSpacePoint`, `sectionSpaceFamily`: the vertex of `Γ` given by `a` and the map
  `Fun(B, T) ⟶ Γ` given by `e`.
- `exists_isInitial_fixedSourceComma_sectionSpace`: a section of `E ⟶ B` with initial values in the
  fibres gives an initial object of `Fun(B, T) ×_Γ Γ^{a/}`.
- `isFiberInitial_relativeUndercategoryProjection`: an initial object of `T ×_{X_s} (X_s)^{a(β)/}`
  gives a vertex of `E` that is initial in its fibre.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (IsInitial sectionSpace sectionSpaceHomEquiv
  sectionSpaceHomEquiv_comp_parameter)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X S B T : SSet.{u}} (p : X ⟶ S) (b : B ⟶ S)

/-- The vertex of the ∞-category of sections of `p` over `b` given by a map `a : B ⟶ X` over `S`. -/
def sectionSpacePoint (a : B ⟶ X) (ha : a ≫ p = b) : (sectionSpace p b) _⦋0⦌ :=
  SSet.yonedaEquiv ((sectionSpaceHomEquiv p b Δ[0]).symm
    ⟨fst B Δ[0] ≫ a, by rw [Category.assoc, ha]⟩)

theorem sectionSpaceHomEquiv_const_sectionSpacePoint (a : B ⟶ X) (ha : a ≫ p = b) (K : SSet.{u}) :
    (sectionSpaceHomEquiv p b K (SSet.const (sectionSpacePoint p b a ha))).val = fst B K ≫ a := by
  let k : K ⟶ (Δ[0] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have h : (SSet.const (sectionSpacePoint p b a ha) : K ⟶ _) =
      k ≫ (sectionSpaceHomEquiv p b Δ[0]).symm ⟨fst B Δ[0] ≫ a, by rw [Category.assoc, ha]⟩ := by
    rw [← SSet.comp_const k, sectionSpacePoint, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  rw [h, sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
  exact CartesianMonoidalCategory.whiskerLeft_fst_assoc _ _ _

/-- The map `Fun(B, T) ⟶ Γ_b(p)` induced by a family `e : B × T ⟶ X` over `S`. -/
def sectionSpaceFamily (e : B ⊗ T ⟶ X) (he : e ≫ p = fst _ _ ≫ b) :
    (ihom B).obj T ⟶ sectionSpace p b :=
  (sectionSpaceHomEquiv p b _).symm ⟨lift (fst _ _) (uncurry (𝟙 _)) ≫ e, by
    rw [Category.assoc, he, CartesianMonoidalCategory.lift_fst_assoc]⟩

theorem sectionSpaceHomEquiv_comp_sectionSpaceFamily (e : B ⊗ T ⟶ X) (he : e ≫ p = fst _ _ ≫ b)
    {K : SSet.{u}} (t : K ⟶ (ihom B).obj T) :
    (sectionSpaceHomEquiv p b K (t ≫ sectionSpaceFamily p b e he)).val =
      lift (fst _ _) (uncurry t) ≫ e := by
  rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceFamily, Equiv.apply_symm_apply]
  dsimp only
  rw [CartesianMonoidalCategory.comp_lift_assoc, CartesianMonoidalCategory.whiskerLeft_fst,
    ← uncurry_natural_left, Category.comp_id]

variable {p b} {a : B ⟶ X} {e : B ⊗ T ⟶ X} (ha : a ≫ p = b) (he : e ≫ p = fst _ _ ≫ b)

private theorem hom_over_assoc {K : SSet.{u}} (D : RelativeUndercategoryData p b a e (B ⊗ K))
    (hD : D.base = fst B K) : ((α_ B K Δ[1]).inv ≫ D.hom) ≫ p = fst _ _ ≫ b := by
  rw [Category.assoc, D.over, hD, CartesianMonoidalCategory.associator_inv_fst_fst_assoc]

/-- Sections of the relative undercategory, with parameters, are maps to
`Fun(B, T) ×_Γ Γ^{a/}`, where `Γ` is the ∞-category of sections of `p` over `b`. -/
private def sectionCommaEquiv (K : SSet.{u}) :
    (K ⟶ sectionSpace (relativeUndercategoryProjection p b a e) (𝟙 B)) ≃
      (K ⟶ fixedSourceComma (sectionSpacePoint p b a ha) (sectionSpaceFamily p b e he)) where
  toFun s :=
    let s' := sectionSpaceHomEquiv _ _ _ s
    let D := relativeUndercategoryEquiv p b a e _ s'.val
    have hD : D.base = fst B K :=
      (relativeUndercategoryEquiv_base p b a e _).trans (s'.property.trans (Category.comp_id _))
    fixedSourceCommaLift (curry D.target)
      ((sectionSpaceHomEquiv p b (K ⊗ Δ[1])).symm ⟨(α_ B K Δ[1]).inv ≫ D.hom, hom_over_assoc D hD⟩)
      (by
        apply sectionSpace_hom_ext
        rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply,
          sectionSpaceHomEquiv_const_sectionSpacePoint, ← hD, ← D.zero, ← Category.assoc]
        rfl)
      (by
        apply sectionSpace_hom_ext
        rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply,
          sectionSpaceHomEquiv_comp_sectionSpaceFamily, uncurry_curry, ← hD, ← D.one,
          ← Category.assoc]
        rfl)
  invFun c :=
    let C := fixedSourceCommaEquiv _ _ _ c
    let h := sectionSpaceHomEquiv p b _ C.val.2
    (sectionSpaceHomEquiv _ _ _).symm ⟨(relativeUndercategoryEquiv p b a e (B ⊗ K)).symm
      { base := fst B K
        target := uncurry C.val.1
        hom := (α_ B K Δ[1]).hom ≫ h.val
        over := by
          rw [Category.assoc, h.property, CartesianMonoidalCategory.associator_hom_fst_assoc]
        zero := by
          rw [← sectionSpaceHomEquiv_const_sectionSpacePoint p b a ha, ← C.property.1,
            sectionSpaceHomEquiv_comp_parameter]
          rfl
        one := by
          rw [← sectionSpaceHomEquiv_comp_sectionSpaceFamily p b e he, ← C.property.2,
            sectionSpaceHomEquiv_comp_parameter]
          rfl }, by
      rw [relativeUndercategoryEquiv_symm_projection, Category.comp_id]⟩
  left_inv s := by
    apply (sectionSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_eq]
    apply RelativeUndercategoryData.ext
    · exact ((relativeUndercategoryEquiv_base p b a e _).trans
        ((sectionSpaceHomEquiv _ _ _ s).property.trans (Category.comp_id _))).symm
    · dsimp only
      rw [fixedSourceCommaEquiv_lift, uncurry_curry]
    · dsimp only
      rw [fixedSourceCommaEquiv_lift, Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]
  right_inv c := by
    apply fixedSourceComma_hom_ext
    rw [fixedSourceCommaEquiv_lift]
    apply Prod.ext
    · dsimp only
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, curry_uncurry]
    · dsimp only
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      dsimp only
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

private theorem sectionCommaEquiv_natural {K L : SSet.{u}} (i : K ⟶ L)
    (s : L ⟶ sectionSpace (relativeUndercategoryProjection p b a e) (𝟙 B)) :
    sectionCommaEquiv ha he K (i ≫ s) = i ≫ sectionCommaEquiv ha he L s := by
  dsimp only [sectionCommaEquiv, Equiv.coe_fn_mk]
  rw [comp_fixedSourceCommaLift]
  apply fixedSourceComma_hom_ext
  rw [fixedSourceCommaEquiv_lift, fixedSourceCommaEquiv_lift]
  have h := sectionSpaceHomEquiv_comp_parameter (relativeUndercategoryProjection p b a e) (𝟙 B) s i
  apply Prod.ext
  · dsimp only
    rw [h, relativeUndercategoryEquiv_precomp, ← curry_natural_left]
    rfl
  · dsimp only
    apply sectionSpace_hom_ext
    refine (congrArg Subtype.val (Equiv.apply_symm_apply _ _)).trans ?_
    refine Eq.trans ?_ (sectionSpaceHomEquiv_comp_parameter p b _ (i ▷ Δ[1])).symm
    refine Eq.trans ?_ (congrArg (B ◁ (i ▷ Δ[1]) ≫ ·)
      (congrArg Subtype.val (Equiv.apply_symm_apply (sectionSpaceHomEquiv p b _) _))).symm
    dsimp only
    rw [h, relativeUndercategoryEquiv_precomp, RelativeUndercategoryData.restrict_hom,
      ← Category.assoc, ← Category.assoc]
    congr 1

/-- A section `q` of the relative undercategory with initial values in all fibres gives an initial
object of `Fun(B, T) ×_Γ Γ^{a/}`; its component in `Fun(B, T)` is the target of `q`. -/
theorem exists_isInitial_fixedSourceComma_sectionSpace
    (hE : IsCartesianFibration (relativeUndercategoryProjection p b a e))
    (q : B ⟶ relativeUndercategory p b a e)
    (hq : q ≫ relativeUndercategoryProjection p b a e = 𝟙 B)
    (h : ∀ β : B _⦋0⦌, IsFiberInitial (relativeUndercategoryProjection p b a e)
      (q.app (op ⦋0⦌) β)) :
    ∃ σ : (Δ[0] : SSet.{u}) ⟶
        fixedSourceComma (sectionSpacePoint p b a ha) (sectionSpaceFamily p b e he),
      IsInitial _ (SSet.yonedaEquiv σ) ∧
      SSet.yonedaEquiv (σ ≫ fixedSourceCommaProjection _ _) =
        functionSpaceVertexEquiv B T (relativeUndercategoryEquiv p b a e B q).target := by
  have hi : IsInitial _ (sectionVertex _ q hq) :=
    isInitial_sectionVertex_of_fiberInitial hE q hq h
  let s := (sectionSpaceHomEquiv (relativeUndercategoryProjection p b a e) (𝟙 B) Δ[0]).symm
    ⟨fst B Δ[0] ≫ q, by rw [Category.assoc, hq]⟩
  refine ⟨sectionCommaEquiv ha he _ s,
    (isInitial_iff_of_homEquiv _ (sectionCommaEquiv_natural ha he) s).1 hi, ?_⟩
  have h₁ : sectionCommaEquiv ha he _ s ≫ fixedSourceCommaProjection _ _ =
      curry (fst B Δ[0] ≫ (relativeUndercategoryEquiv p b a e B q).target) := by
    refine (fixedSourceCommaLift_projection _ _ _ _).trans ?_
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [relativeUndercategoryEquiv_precomp]
    rfl
  have h₂ : curry (fst B Δ[0] ≫ (relativeUndercategoryEquiv p b a e B q).target) =
      LeanFormalizations.Quasicategories.functionSpaceDiagramPoint
        (relativeUndercategoryEquiv p b a e B q).target := by
    apply uncurry_injective
    rw [uncurry_curry]
    have h₃ := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
      (relativeUndercategoryEquiv p b a e B q).target (Δ[0] : SSet.{u})
    rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _),
      Category.id_comp] at h₃
    exact h₃.symm
  rw [h₁, h₂]
  exact Equiv.apply_symm_apply _ _

/-! ### The fibres -/

variable {β : B _⦋0⦌} {s : S _⦋0⦌}

private def fibreCommaEquiv (hβ : b.app (op ⦋0⦌) β = s)
    (x : (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
    (hx : x ≫ pullback.fst _ _ = SSet.const β ≫ a)
    (g : T ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
    (hg : g ≫ pullback.fst _ _ = lift (SSet.const β) (𝟙 T) ≫ e) (K : SSet.{u}) :
    (K ⟶ pullback (relativeUndercategoryProjection p b a e)
      (SSet.const β : (Δ[0] : SSet.{u}) ⟶ B)) ≃
      (K ⟶ fixedSourceComma (SSet.yonedaEquiv x) g) where
  toFun k :=
    let D := relativeUndercategoryEquiv p b a e K (k ≫ pullback.fst _ _)
    have hD : D.base = SSet.const β := by
      rw [relativeUndercategoryEquiv_base, Category.assoc, pullback.condition, ← Category.assoc,
        SSet.comp_const]
    fixedSourceCommaLift D.target
      (pullback.lift D.hom (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by
        rw [D.over, hD, SSet.const_comp, SSet.comp_const, SSet.comp_const, hβ]))
      (by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, D.zero, hD, SSet.const_comp, SSet.const_comp]
          have h := congrArg SSet.yonedaEquiv hx
          rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp] at h
          rw [h]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, D.one, hD, Category.assoc, hg,
            CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const, Category.comp_id]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
  invFun c :=
    let C := fixedSourceCommaEquiv _ _ _ c
    pullback.lift ((relativeUndercategoryEquiv p b a e K).symm
      { base := SSet.const β
        target := C.val.1
        hom := C.val.2 ≫ pullback.fst _ _
        over := by
          rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const,
            SSet.const_comp, SSet.comp_const, hβ]
        zero := by
          rw [← Category.assoc, C.property.1, SSet.const_comp, SSet.const_comp]
          have h := congrArg SSet.yonedaEquiv hx
          rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp] at h
          rw [h]
        one := by
          rw [← Category.assoc, C.property.2, Category.assoc, hg,
            CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const, Category.comp_id] })
      (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      ((relativeUndercategoryEquiv_symm_projection _ _ _ _ _).trans (SSet.comp_const _ _).symm)
  left_inv k := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Equiv.symm_apply_eq]
      apply RelativeUndercategoryData.ext
      · dsimp only
        rw [relativeUndercategoryEquiv_base, Category.assoc, pullback.condition, ← Category.assoc,
          SSet.comp_const]
      · dsimp only
        rw [fixedSourceCommaEquiv_lift]
      · dsimp only
        rw [fixedSourceCommaEquiv_lift, pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv c := by
    apply fixedSourceComma_hom_ext
    rw [fixedSourceCommaEquiv_lift]
    apply Prod.ext
    · dsimp only
      rw [pullback.lift_fst, Equiv.apply_symm_apply]
    · apply pullback.hom_ext
      · dsimp only
        rw [pullback.lift_fst, pullback.lift_fst, Equiv.apply_symm_apply]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem fibreCommaEquiv_natural (hβ : b.app (op ⦋0⦌) β = s)
    (x : (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
    (hx : x ≫ pullback.fst _ _ = SSet.const β ≫ a)
    (g : T ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
    (hg : g ≫ pullback.fst _ _ = lift (SSet.const β) (𝟙 T) ≫ e) {K L : SSet.{u}} (i : K ⟶ L)
    (k : L ⟶ pullback (relativeUndercategoryProjection p b a e)
      (SSet.const β : (Δ[0] : SSet.{u}) ⟶ B)) :
    fibreCommaEquiv hβ x hx g hg K (i ≫ k) = i ≫ fibreCommaEquiv hβ x hx g hg L k := by
  dsimp only [fibreCommaEquiv, Equiv.coe_fn_mk]
  rw [comp_fixedSourceCommaLift]
  apply fixedSourceComma_hom_ext
  rw [fixedSourceCommaEquiv_lift, fixedSourceCommaEquiv_lift]
  apply Prod.ext
  · dsimp only
    rw [Category.assoc, relativeUndercategoryEquiv_precomp]
    rfl
  · apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (i ▷ Δ[1] ≫ ·) (pullback.lift_fst _ _ _))).symm
      rw [Category.assoc, relativeUndercategoryEquiv_precomp]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The fibre of the relative undercategory over a vertex `β` of `B` is the pullback
`T ×_{X_s} (X_s)^{a(β)/}`, where `s = b(β)`. So an initial object of the latter gives a vertex of
the relative undercategory that is initial in its fibre. -/
theorem isFiberInitial_relativeUndercategoryProjection (hβ : b.app (op ⦋0⦌) β = s)
    (x : (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
    (hx : x ≫ pullback.fst _ _ = SSet.const β ≫ a)
    (g : T ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
    (hg : g ≫ pullback.fst _ _ = lift (SSet.const β) (𝟙 T) ≫ e)
    (z : (Δ[0] : SSet.{u}) ⟶ fixedSourceComma (SSet.yonedaEquiv x) g)
    (hz : IsInitial _ (SSet.yonedaEquiv z)) (w : (Δ[0] : SSet.{u}) ⟶ relativeUndercategory p b a e)
    (hw : w ≫ relativeUndercategoryProjection p b a e = SSet.const β)
    (hw₁ : (relativeUndercategoryEquiv p b a e _ w).target = (fixedSourceCommaEquiv _ _ _ z).val.1)
    (hw₂ : (relativeUndercategoryEquiv p b a e _ w).hom =
      (fixedSourceCommaEquiv _ _ _ z).val.2 ≫ pullback.fst _ _) :
    IsFiberInitial (relativeUndercategoryProjection p b a e) (SSet.yonedaEquiv w) := by
  let k := (fibreCommaEquiv hβ x hx g hg _).symm z
  have hk : IsInitial _ (SSet.yonedaEquiv k) := by
    rw [isInitial_iff_of_homEquiv _ (fibreCommaEquiv_natural hβ x hx g hg), Equiv.apply_symm_apply]
    exact hz
  have hkw : k ≫ pullback.fst _ _ = w := by
    refine (pullback.lift_fst _ _ _).trans ?_
    rw [Equiv.symm_apply_eq]
    apply RelativeUndercategoryData.ext
    · exact ((relativeUndercategoryEquiv_base p b a e w).trans hw).symm
    · exact hw₁.symm
    · exact hw₂.symm
  have h : (relativeUndercategoryProjection p b a e).app (op ⦋0⦌) (SSet.yonedaEquiv w) = β := by
    rw [← SSet.yonedaEquiv_comp, hw, SSet.yonedaEquiv_const]
  rw [isFiberInitial_iff _ h]
  convert hk using 1
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply pullback.hom_ext
  · rw [hkw]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact strictFiberVertex_fst _ _ _
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end

end HigherToposTheory
