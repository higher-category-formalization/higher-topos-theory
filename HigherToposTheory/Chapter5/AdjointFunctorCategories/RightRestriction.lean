module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RestrictionVertices
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RightComparison
public import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
public import HigherToposTheory.Chapter4.RelativeColimitBaseChange

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet Opposite
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev Pt := (Δ[0] : SSet.{u})
private abbrev Interval := (Δ[1] : SSet.{u})

open RightExtensionCylinder

private abbrev rightVertex {C D : SSet.{u}} (g : D ⟶ C) :=
  SSet.yonedaEquiv (curry (fst D Pt ≫ g))

private abbrev rightRestriction {C D : SSet.{u}} (g : D ⟶ C) :=
  fixedRestriction (sourceIn g) (rightVertex (𝟙 C))

private theorem curry_fst_comp_const {C D K : SSet.{u}} (g : D ⟶ C) :
    curry (fst D K ≫ g) = (SSet.const (X := K) (rightVertex g) : K ⟶ (ihom D).obj C) := by
  have h : (SSet.const (X := Pt) (rightVertex g) : Pt ⟶ (ihom D).obj C) =
      curry (fst D Pt ≫ g) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  apply uncurry_injective
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from K), h,
    uncurry_natural_left, uncurry_curry, uncurry_curry, whiskerLeft_fst_assoc]

private theorem ι₀_associator_inv (D K : SSet.{u}) :
    D ◁ leftCylinderEndpoint 0 K ≫ (α_ D Interval K).inv =
      (SSet.ι₀ : D ⟶ D ⊗ Interval) ▷ K := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.ι₀, SSet.comp_const]
  · simp [leftCylinderEndpoint]

private def rightCylinderUncurry {C D K : SSet.{u}} (g : D ⟶ C) :
    { b : (D ⊗ Interval) ⊗ K ⟶ C //
        ((SSet.ι₀ : D ⟶ D ⊗ Interval) ▷ K) ≫ b = fst D K ≫ g } ≃
      { a : Interval ⊗ K ⟶ (ihom D).obj C // leftCylinderEndpoint 0 K ≫ a = SSet.const (rightVertex g) } where
  toFun b := ⟨curry ((α_ D Interval K).inv ≫ b.val), by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ι₀_associator_inv, b.property,
      ← curry_fst_comp_const, uncurry_curry]⟩
  invFun a := ⟨(α_ D Interval K).hom ≫ uncurry a.val, by
    rw [← ι₀_associator_inv, Category.assoc, Iso.inv_hom_id_assoc, ← uncurry_natural_left, a.property,
      ← curry_fst_comp_const, uncurry_curry]⟩
  left_inv b := Subtype.ext (by simp [uncurry_curry])
  right_inv a := Subtype.ext (by simp [curry_uncurry])

private theorem rightCylinderParamPushout {C D K : SSet.{u}} (g : D ⟶ C) :
    IsPushout ((SSet.ι₀ : D ⟶ D ⊗ Interval) ▷ K) (g ▷ K)
      (prismIn g ▷ K) (sourceIn g ▷ K) :=
  (RightExtensionCylinder.isPushout g).map (tensorRight K)

private def rightCylinderRestrict {C D K : SSet.{u}} (g : D ⟶ C) :
    { b : RightExtensionCylinder g ⊗ K ⟶ C // sourceIn g ▷ K ≫ b = fst C K ≫ 𝟙 C } ≃
      { b : (D ⊗ Interval) ⊗ K ⟶ C //
        ((SSet.ι₀ : D ⟶ D ⊗ Interval) ▷ K) ≫ b = fst D K ≫ g } where
  toFun b := ⟨(prismIn g ▷ K) ≫ b.val, by
    rw [← Category.assoc, (rightCylinderParamPushout g).w, Category.assoc, b.property,
      Category.comp_id, whiskerRight_fst]⟩
  invFun b := ⟨(rightCylinderParamPushout g).desc b.val (fst C K ≫ 𝟙 C)
    (by rw [b.property, Category.comp_id, whiskerRight_fst]),
    (rightCylinderParamPushout g).inr_desc _ _ _⟩
  left_inv b := Subtype.ext (by
    apply (rightCylinderParamPushout g).hom_ext
    · rw [IsPushout.inl_desc]
    · rw [IsPushout.inr_desc, b.property])
  right_inv b := Subtype.ext ((rightCylinderParamPushout g).inl_desc _ _ _)

/-- Probes of the right cylinder under the identity are the actual arrows with fixed source g. -/
def rightRestrictionHomEquiv {C D K : SSet.{u}} (g : D ⟶ C) :
    (K ⟶ rightRestriction g) ≃ (K ⟶ fixedSourceArrows (rightVertex g)) :=
  (fixedRestrictionHomEquiv (K := K) (sourceIn g) (𝟙 C)).trans
    ((rightCylinderRestrict g).trans ((rightCylinderUncurry g).trans (fixedSourceArrowsHomEquiv _).symm))

private theorem rightRestrictionHomEquiv_cylinder {C D K : SSet.{u}} (g : D ⟶ C)
    (a : K ⟶ rightRestriction g) :
    (fixedSourceArrowsHomEquiv (rightVertex g) (rightRestrictionHomEquiv g a)).val =
      curry ((α_ D Interval K).inv ≫ (prismIn g ▷ K) ≫ uncurry (a ≫ pullback.fst _ _)) := by
  unfold rightRestrictionHomEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  change curry ((α_ D Interval K).inv ≫
      ((prismIn g ▷ K) ≫ (fixedRestrictionHomEquiv (sourceIn g) (𝟙 C) a).val)) = _
  rw [fixedRestrictionHomEquiv_val]

private theorem rightRestrictionHomEquiv_naturality {C D K L : SSet.{u}} (g : D ⟶ C)
    (a : K ⟶ rightRestriction g) (b : L ⟶ K) :
    rightRestrictionHomEquiv g (b ≫ a) = b ≫ rightRestrictionHomEquiv g a := by
  apply (fixedSourceArrowsHomEquiv (rightVertex g)).injective
  apply Subtype.ext
  rw [fixedSourceArrowsHomEquiv_naturality, rightRestrictionHomEquiv_cylinder,
    rightRestrictionHomEquiv_cylinder, ← curry_natural_left, Category.assoc b,
    uncurry_natural_left]
  congr 1

/-- The right strict restriction fiber is the source fiber of the arrow space of the actual functor. -/
def rightRestrictionIso {C D : SSet.{u}} (g : D ⟶ C) :
    rightRestriction g ≅ fixedSourceArrows (rightVertex g) :=
  Yoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun K ↦ (rightRestrictionHomEquiv (K := K.unop) g).toIso) (fun b ↦ by
      ext a
      exact rightRestrictionHomEquiv_naturality g a b.unop))

theorem rightRestrictionIso_hom {C D K : SSet.{u}} (g : D ⟶ C) (a : K ⟶ rightRestriction g) :
    a ≫ (rightRestrictionIso g).hom = rightRestrictionHomEquiv g a := by
  change a ≫ rightRestrictionHomEquiv g (𝟙 _) = _
  rw [← rightRestrictionHomEquiv_naturality, Category.comp_id]


/-- The source-coordinate map of the right comparison represents the literal identity arrow. -/
theorem rightRestrictionIso_identity_cylinder {C D : SSet.{u}} (g : D ⟶ C) :
    let h := comparison g ≫ CartesianIntervalCorrespondence.sourceCoordinate g
    let v := fixedRestrictionVertex (sourceIn g) (𝟙 C) h
      (sourceIn_comparison_sourceCoordinate g)
    (fixedSourceArrowsHomEquiv (rightVertex g)
      (SSet.yonedaEquiv.symm v ≫ (rightRestrictionIso g).hom)).val = SSet.const (rightVertex g) := by
  dsimp only
  rw [rightRestrictionIso_hom, rightRestrictionHomEquiv_cylinder, ← fixedRestrictionHomEquiv_val]
  rw [fixedRestrictionVertex_spec, whiskerRight_fst_assoc, prismIn_comparison_sourceCoordinate,
    ← curry_fst_comp_const]
  congr 1


end
end HigherToposTheory.AdjointFunctorCategories
