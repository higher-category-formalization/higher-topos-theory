module

public import HigherToposTheory.Chapter4.FatOvercategory
public import HigherToposTheory.Chapter4.FatUndercategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Two-endpoint pullbacks for fat slices

The pullback in the proof of [HTT Lemma 5.4.5.13, printed p. 441](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=459)
uses the two ends `(p, const_c)`. The dual pullback in the proof of
[HTT Corollary 5.4.6.7, printed p. 448](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=466)
uses `(const_c, p)`. The vertex `c` varies in the ambient simplicial set.

See [Hub #2872](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2872).
Giulio Lo Monaco identified the missing endpoint, [David Yang proposed the two-endpoint correction](https://mathoverflow.net/questions/320575/stability-of-accessible-infty-categories-under-some-operations#comment799200_320575), and Yonatan Harpaz endorsed it in the
[original MathOverflow discussion](https://mathoverflow.net/questions/320575/stability-of-accessible-infty-categories-under-some-operations).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The restrictions of a `K × Δ¹` cylinder to its ordered endpoints. -/
def fatSliceEndpointRestrictions (K X : SSet.{u}) :
    (ihom (K ⊗ Δ[1])).obj X ⟶ (ihom K).obj X ⊗ (ihom K).obj X :=
  lift ((pre (SSet.ι₀ (X := K))).app X) ((pre (SSet.ι₁ (X := K))).app X)

/-- The endpoint pair `c ↦ (p, const_c)` of a cocone. -/
def fatUndercategoryEndpointValues {K X : SSet.{u}} (p : K ⟶ X) :
    X ⟶ (ihom K).obj X ⊗ (ihom K).obj X :=
  lift (curry (fst K X ≫ p)) (curry (snd K X))

/-- The endpoint pair `c ↦ (const_c, p)` of a cone. -/
def fatOvercategoryEndpointValues {K X : SSet.{u}} (p : K ⟶ X) :
    X ⟶ (ihom K).obj X ⊗ (ihom K).obj X :=
  lift (curry (snd K X)) (curry (fst K X ≫ p))

variable {A B K T X : SSet.{u}}

/-- Put the interval next to the diagram factor, so that the test object is the currying
parameter in either order of the join. -/
private def cylinderReorder (e : A ⊗ B ≅ K ⊗ T) :
    (A ⊗ B) ⊗ Δ[1] ≅ (K ⊗ Δ[1]) ⊗ T :=
  whiskerRightIso e Δ[1] ≪≫ α_ K T Δ[1] ≪≫
    whiskerLeftIso K (β_ T Δ[1]) ≪≫ (α_ K Δ[1] T).symm

@[reassoc]
private theorem zero_cylinderReorder (e : A ⊗ B ≅ K ⊗ T) :
    SSet.ι₀ ≫ (cylinderReorder e).hom = e.hom ≫ (SSet.ι₀ ▷ T) := by
  simp only [cylinderReorder, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, SSet.ι₀_comp_assoc]
  rfl

@[reassoc]
private theorem one_cylinderReorder (e : A ⊗ B ≅ K ⊗ T) :
    SSet.ι₁ ≫ (cylinderReorder e).hom = e.hom ≫ (SSet.ι₁ ▷ T) := by
  simp only [cylinderReorder, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, SSet.ι₁_comp_assoc]
  rfl

private def cylinderTranspose (e : A ⊗ B ≅ K ⊗ T) (d : fatJoin A B ⟶ X) :
    T ⟶ (ihom (K ⊗ Δ[1])).obj X :=
  curry ((cylinderReorder e).inv ≫ fatJoinCylinder A B ≫ d)

private theorem uncurry_cylinderTranspose_zero (e : A ⊗ B ≅ K ⊗ T) (d : fatJoin A B ⟶ X) :
    uncurry (cylinderTranspose e d ≫ (pre (SSet.ι₀ (X := K))).app X) =
      e.inv ≫ fst A B ≫ fatJoinInl A B ≫ d := by
  rw [uncurry_pre_app, cylinderTranspose, uncurry_curry]
  conv_lhs => rw [← Iso.inv_hom_id_assoc e (SSet.ι₀ ▷ T)]
  simp only [Category.assoc, ← zero_cylinderReorder_assoc,
    Iso.hom_inv_id_assoc, ι₀_fatJoinCylinder_assoc]

private theorem uncurry_cylinderTranspose_one (e : A ⊗ B ≅ K ⊗ T) (d : fatJoin A B ⟶ X) :
    uncurry (cylinderTranspose e d ≫ (pre (SSet.ι₁ (X := K))).app X) =
      e.inv ≫ snd A B ≫ fatJoinInr A B ≫ d := by
  rw [uncurry_pre_app, cylinderTranspose, uncurry_curry]
  conv_lhs => rw [← Iso.inv_hom_id_assoc e (SSet.ι₁ ▷ T)]
  simp only [Category.assoc, ← one_cylinderReorder_assoc,
    Iso.hom_inv_id_assoc, ι₁_fatJoinCylinder_assoc]

/-- Extend a cylinder and its specified ends by the original fat-join pushout. -/
private def extendCylinder (e : A ⊗ B ≅ K ⊗ T) (a : A ⟶ X) (b : B ⟶ X)
    (c : T ⟶ (ihom (K ⊗ Δ[1])).obj X)
    (h₀ : uncurry (c ≫ (pre (SSet.ι₀ (X := K))).app X) = e.inv ≫ fst A B ≫ a)
    (h₁ : uncurry (c ≫ (pre (SSet.ι₁ (X := K))).app X) = e.inv ≫ snd A B ≫ b) :
    { d : fatJoin A B ⟶ X //
      fatJoinInl A B ≫ d = a ∧ cylinderTranspose e d = c ∧ fatJoinInr A B ≫ d = b ∧
      ∀ d', fatJoinInl A B ≫ d' = a → cylinderTranspose e d' = c →
        fatJoinInr A B ≫ d' = b → d' = d } := by
  have hzero : SSet.ι₀ ≫ (cylinderReorder e).hom ≫ uncurry c = fst A B ≫ a := by
    rw [zero_cylinderReorder_assoc, ← uncurry_pre_app, h₀, Iso.hom_inv_id_assoc]
  have hone : SSet.ι₁ ≫ (cylinderReorder e).hom ≫ uncurry c = snd A B ≫ b := by
    rw [one_cylinderReorder_assoc, ← uncurry_pre_app, h₁, Iso.hom_inv_id_assoc]
  let d := fatJoin.desc a ((cylinderReorder e).hom ≫ uncurry c) b
    (by simpa only [Category.assoc] using hzero) (by simpa only [Category.assoc] using hone)
  have hc : cylinderTranspose e d = c := by
    simp only [cylinderTranspose, d, fatJoin.cylinder_desc, Iso.inv_hom_id_assoc, curry_uncurry]
  refine ⟨d, by simp [d], hc, by simp [d], fun d' hl hm hr ↦ ?_⟩
  apply fatJoin.hom_ext (hl.trans (by simp [d])) ?_ (hr.trans (by simp [d]))
  have e' := congrArg (fun k ↦ (cylinderReorder e).hom ≫ uncurry k) (hm.trans hc.symm)
  simpa only [cylinderTranspose, uncurry_curry, Iso.hom_inv_id_assoc] using e'

/-- The cylinder of the universal cocone, transposed to `Fun(K × Δ¹, X)`. -/
def fatUndercategoryCylinder (p : K ⟶ X) :
    fatUndercategory p ⟶ (ihom (K ⊗ Δ[1])).obj X :=
  cylinderTranspose (Iso.refl _) (fatUndercategoryHomEquiv p _ (𝟙 _)).val

/-- The cylinder of the universal cone, transposed to `Fun(K × Δ¹, X)`. -/
def fatOvercategoryCylinder (p : K ⟶ X) :
    fatOvercategory p ⟶ (ihom (K ⊗ Δ[1])).obj X :=
  cylinderTranspose (β_ _ _) (fatOvercategoryHomEquiv p _ (𝟙 _)).val

private theorem comp_fatUndercategoryCylinder (p : K ⟶ X) (f : T ⟶ fatUndercategory p) :
    f ≫ fatUndercategoryCylinder p =
      cylinderTranspose (Iso.refl _) (fatUndercategoryHomEquiv p T f).val := by
  have h := fatUndercategoryHomEquiv_naturality p f (𝟙 _)
  rw [Category.comp_id] at h
  rw [fatUndercategoryCylinder, h, cylinderTranspose, cylinderTranspose, fatJoin.cylinder_map_assoc,
    ← curry_natural_left]
  rfl

private theorem comp_fatOvercategoryCylinder (p : K ⟶ X) (f : T ⟶ fatOvercategory p) :
    f ≫ fatOvercategoryCylinder p =
      cylinderTranspose (β_ _ _) (fatOvercategoryHomEquiv p T f).val := by
  have h := fatOvercategoryHomEquiv_naturality p f (𝟙 _)
  rw [Category.comp_id] at h
  rw [fatOvercategoryCylinder, h, cylinderTranspose, cylinderTranspose, fatJoin.cylinder_map_assoc,
    ← curry_natural_left]
  rfl

private theorem underEndpointCompatibility (p : K ⟶ X) (f : T ⟶ fatUndercategory p) :
    (f ≫ fatUndercategoryProjection p) ≫ fatUndercategoryEndpointValues p =
      (f ≫ fatUndercategoryCylinder p) ≫ fatSliceEndpointRestrictions K X := by
  apply CartesianMonoidalCategory.hom_ext <;> apply uncurry_injective
  · simp only [Category.assoc, fatUndercategoryEndpointValues, fatSliceEndpointRestrictions, lift_fst]
    rw [← Category.assoc f (fatUndercategoryCylinder p), comp_fatUndercategoryCylinder,
      uncurry_cylinderTranspose_zero,
      (fatUndercategoryHomEquiv p T f).property]
    simp [uncurry_natural_left, whiskerLeft_fst_assoc]
  · simp only [Category.assoc, fatUndercategoryEndpointValues, fatSliceEndpointRestrictions, lift_snd]
    rw [← Category.assoc f (fatUndercategoryCylinder p), comp_fatUndercategoryCylinder,
      uncurry_cylinderTranspose_one,
      ← fatUndercategoryProjection_homEquiv]
    simp [uncurry_natural_left, whiskerLeft_snd]

private theorem overEndpointCompatibility (p : K ⟶ X) (f : T ⟶ fatOvercategory p) :
    (f ≫ fatOvercategoryProjection p) ≫ fatOvercategoryEndpointValues p =
      (f ≫ fatOvercategoryCylinder p) ≫ fatSliceEndpointRestrictions K X := by
  apply CartesianMonoidalCategory.hom_ext <;> apply uncurry_injective
  · simp only [Category.assoc, fatOvercategoryEndpointValues, fatSliceEndpointRestrictions, lift_fst]
    rw [← Category.assoc f (fatOvercategoryCylinder p), comp_fatOvercategoryCylinder,
      uncurry_cylinderTranspose_zero,
      ← fatOvercategoryProjection_homEquiv]
    simp [uncurry_natural_left, whiskerLeft_snd]
  · simp only [Category.assoc, fatOvercategoryEndpointValues, fatSliceEndpointRestrictions, lift_snd]
    rw [← Category.assoc f (fatOvercategoryCylinder p), comp_fatOvercategoryCylinder,
      uncurry_cylinderTranspose_one,
      (fatOvercategoryHomEquiv p T f).property]
    simp [uncurry_natural_left, whiskerLeft_fst_assoc]

/-- The corrected pullback in the proof of HTT Lemma 5.4.5.13, with the original apex projection. -/
theorem isPullback_fatUndercategoryEndpoints (p : K ⟶ X) :
    IsPullback (fatUndercategoryProjection p) (fatUndercategoryCylinder p)
      (fatUndercategoryEndpointValues p) (fatSliceEndpointRestrictions K X) := by
  have w := underEndpointCompatibility p (𝟙 _)
  simp only [Category.id_comp] at w
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ w) fun s ↦ ?_)
  have h₀ := congrArg (· ≫ fst _ _) s.condition.symm
  have h₁ := congrArg (· ≫ snd _ _) s.condition.symm
  simp only [Category.assoc, fatSliceEndpointRestrictions, fatUndercategoryEndpointValues,
    lift_fst, lift_snd] at h₀ h₁
  obtain ⟨d, hl, hc, hr, hu⟩ := extendCylinder (Iso.refl (K ⊗ s.pt)) p s.fst s.snd
    (by rw [h₀, uncurry_natural_left, uncurry_curry]; simp)
    (by rw [h₁, uncurry_natural_left, uncurry_curry]; simp)
  let m := (fatUndercategoryHomEquiv p s.pt).symm ⟨d, hl⟩
  have hm : fatUndercategoryHomEquiv p s.pt m = ⟨d, hl⟩ := Equiv.apply_symm_apply _ _
  refine ⟨m, ?_, ?_, fun {n} hn₁ hn₂ ↦ ?_⟩
  · rw [PullbackCone.mk_fst, fatUndercategoryProjection_homEquiv, hm]
    exact hr
  · rw [PullbackCone.mk_snd, comp_fatUndercategoryCylinder, hm]
    exact hc
  · apply (fatUndercategoryHomEquiv p s.pt).injective
    rw [hm]
    apply Subtype.ext
    exact hu _ (fatUndercategoryHomEquiv p s.pt n).property
      ((comp_fatUndercategoryCylinder p n).symm.trans hn₂)
      ((fatUndercategoryProjection_homEquiv p n).symm.trans hn₁)

/-- The corrected pullback in the proof of HTT Corollary 5.4.6.7, with the original apex projection. -/
theorem isPullback_fatOvercategoryEndpoints (p : K ⟶ X) :
    IsPullback (fatOvercategoryProjection p) (fatOvercategoryCylinder p)
      (fatOvercategoryEndpointValues p) (fatSliceEndpointRestrictions K X) := by
  have w := overEndpointCompatibility p (𝟙 _)
  simp only [Category.id_comp] at w
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ w) fun s ↦ ?_)
  have h₀ := congrArg (· ≫ fst _ _) s.condition.symm
  have h₁ := congrArg (· ≫ snd _ _) s.condition.symm
  simp only [Category.assoc, fatSliceEndpointRestrictions, fatOvercategoryEndpointValues,
    lift_fst, lift_snd] at h₀ h₁
  obtain ⟨d, hl, hc, hr, hu⟩ := extendCylinder (β_ s.pt K) s.fst p s.snd
    (by rw [h₀, uncurry_natural_left, uncurry_curry]; simp)
    (by rw [h₁, uncurry_natural_left, uncurry_curry]; simp)
  let m := (fatOvercategoryHomEquiv p s.pt).symm ⟨d, hr⟩
  have hm : fatOvercategoryHomEquiv p s.pt m = ⟨d, hr⟩ := Equiv.apply_symm_apply _ _
  refine ⟨m, ?_, ?_, fun {n} hn₁ hn₂ ↦ ?_⟩
  · rw [PullbackCone.mk_fst, fatOvercategoryProjection_homEquiv, hm]
    exact hl
  · rw [PullbackCone.mk_snd, comp_fatOvercategoryCylinder, hm]
    exact hc
  · apply (fatOvercategoryHomEquiv p s.pt).injective
    rw [hm]
    apply Subtype.ext
    exact hu _ ((fatOvercategoryProjection_homEquiv p n).symm.trans hn₁)
      ((comp_fatOvercategoryCylinder p n).symm.trans hn₂)
      (fatOvercategoryHomEquiv p s.pt n).property

end

end HigherToposTheory
