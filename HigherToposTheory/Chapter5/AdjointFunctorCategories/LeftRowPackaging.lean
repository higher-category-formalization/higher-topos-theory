module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.LeftUnitInitiality
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RightRowArrows

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet Opposite
open HigherToposTheory
open LeanFormalizations.Quasicategories
  (leftCylinderEndpoint fixedSourceArrows fixedSourceArrowsTarget boundaryFirstVertex)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev Interval := (Δ[1] : SSet.{u})
private abbrev Pt := (Δ[0] : SSet.{u})

/-- Put the unit interval first and keep the family parameter last. -/
def leftRowPrismSwap (C P : SSet.{u}) : (C ⊗ Interval) ⊗ P ⟶ Interval ⊗ (C ⊗ P) :=
  lift (fst _ _ ≫ snd C Interval) (lift (fst _ _ ≫ fst C Interval) (snd _ _))

private def leftRowPrismUnswap (C P : SSet.{u}) : Interval ⊗ (C ⊗ P) ⟶ (C ⊗ Interval) ⊗ P :=
  lift (lift (snd _ _ ≫ fst C P) (fst _ _)) (snd _ _ ≫ snd C P)

@[reassoc (attr := simp)]
private theorem leftRowPrismSwap_unswap (C P : SSet.{u}) :
    leftRowPrismSwap C P ≫ leftRowPrismUnswap C P = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [leftRowPrismUnswap, Category.assoc, lift_fst, comp_lift]
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftRowPrismSwap]
  · simp [leftRowPrismSwap, leftRowPrismUnswap]

@[reassoc (attr := simp)]
private theorem leftRowPrismUnswap_swap (C P : SSet.{u}) :
    leftRowPrismUnswap C P ≫ leftRowPrismSwap C P = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [leftRowPrismSwap, leftRowPrismUnswap]
  · rw [leftRowPrismSwap, Category.assoc, lift_snd, comp_lift]
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftRowPrismUnswap]

@[reassoc]
private theorem leftRowPrismSwap_natural (C : SSet.{u}) {P Q : SSet.{u}} (j : P ⟶ Q) :
    leftRowPrismSwap C P ≫ Interval ◁ (C ◁ j) =
      (C ⊗ Interval) ◁ j ≫ leftRowPrismSwap C Q := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [leftRowPrismSwap]
  · rw [leftRowPrismSwap, lift_whiskerLeft, lift_snd, lift_whiskerLeft, leftRowPrismSwap]
    simp only [lift_snd, comp_lift]
    apply CartesianMonoidalCategory.hom_ext <;> simp

@[reassoc]
private theorem leftRowPrismSwap_face (C P : SSet.{u}) (i : Fin 2) :
    (IntervalCorrespondence.intervalFace C i ▷ P) ≫ leftRowPrismSwap C P =
      leftCylinderEndpoint i (C ⊗ P) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [leftRowPrismSwap, leftCylinderEndpoint, IntervalCorrespondence.intervalFace, SSet.comp_const]
  · rw [leftRowPrismSwap, Category.assoc, lift_snd, comp_lift, leftCylinderEndpoint, lift_snd]
    apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]

@[reassoc]
theorem rowVertex_leftRowPrismSwap (C : SSet.{u}) {P : SSet.{u}} (z : Pt ⟶ P) :
    fst (C ⊗ Interval) Pt ≫ rowVertex C z ≫ rowPrismSwap C P =
      (C ⊗ Interval) ◁ z ≫ leftRowPrismSwap C P := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [rowVertex, rowPrismSwap, leftRowPrismSwap]
  · simp only [rowPrismSwap, leftRowPrismSwap, lift_snd_assoc, rowVertex, comp_lift]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [whiskerLeft_snd, lift_snd, lift_fst]
      have h : (fst (C ⊗ Interval) Pt ≫ fst C Interval) ≫ stdSimplex.isTerminalObj₀.from C =
          snd (C ⊗ Interval) Pt := stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [Category.assoc] using congrArg (· ≫ z) h


private abbrev leftFiber {C D : SSet.{u}} (f : C ⟶ D) :=
  fixedRestriction (LeftExtensionCylinder.sourceIn f) (SSet.yonedaEquiv (curry (fst C Pt ≫ 𝟙 C)))

private abbrev leftProbe {C D P : SSet.{u}} (f : C ⟶ D) :=
  fixedRestrictionHomEquiv (K := P) (LeftExtensionCylinder.sourceIn f) (𝟙 C)

private theorem leftRowParamPushout {C D P : SSet.{u}} (f : C ⟶ D) :
    IsPushout ((SSet.ι₁ : C ⟶ C ⊗ Interval) ▷ P) (f ▷ P)
      (LeftExtensionCylinder.prismIn f ▷ P) (LeftExtensionCylinder.targetIn f ▷ P) :=
  (LeftExtensionCylinder.isPushout f).map (tensorRight P)

private def leftRowDesc {C D P : SSet.{u}} (f : C ⟶ D)
    (b : P ⟶ fixedSourceArrows (identityFunctorVertex C)) (R : D ⊗ P ⟶ C)
    (h : uncurry (b ≫ fixedSourceArrowsTarget (identityFunctorVertex C)) = f ▷ P ≫ R) :
    LeftExtensionCylinder f ⊗ P ⟶ C :=
  (leftRowParamPushout f).desc (leftRowPrismSwap C P ≫ rowArrowUnit b) R (by
    rw [← Category.assoc, show (SSet.ι₁ : C ⟶ C ⊗ Interval) =
      IntervalCorrespondence.intervalFace C 1 from rfl, leftRowPrismSwap_face, rowArrowUnit_one, h])

private theorem leftRowDesc_source {C D P : SSet.{u}} (f : C ⟶ D)
    (b : P ⟶ fixedSourceArrows (identityFunctorVertex C)) (R : D ⊗ P ⟶ C)
    (h : uncurry (b ≫ fixedSourceArrowsTarget (identityFunctorVertex C)) = f ▷ P ≫ R) :
    LeftExtensionCylinder.sourceIn f ▷ P ≫ leftRowDesc f b R h = fst C P ≫ 𝟙 C := by
  rw [LeftExtensionCylinder.sourceIn, comp_whiskerRight_assoc, leftRowDesc, IsPushout.inl_desc,
    ← Category.assoc, show (SSet.ι₀ : C ⟶ C ⊗ Interval) =
      IntervalCorrespondence.intervalFace C 0 from rfl, leftRowPrismSwap_face, rowArrowUnit_zero,
    Category.comp_id]

/-- Package the given unit row and right family as a probe in the actual strict restriction fiber. -/
def leftRowPackage {C D P : SSet.{u}} (f : C ⟶ D)
    (b : P ⟶ fixedSourceArrows (identityFunctorVertex C)) (R : D ⊗ P ⟶ C)
    (h : uncurry (b ≫ fixedSourceArrowsTarget (identityFunctorVertex C)) = f ▷ P ≫ R) :
    P ⟶ leftFiber f :=
  (leftProbe f).symm ⟨leftRowDesc f b R h, leftRowDesc_source f b R h⟩

@[reassoc]
theorem leftRowPackage_prism {C D P : SSet.{u}} (f : C ⟶ D)
    (b : P ⟶ fixedSourceArrows (identityFunctorVertex C)) (R : D ⊗ P ⟶ C)
    (h : uncurry (b ≫ fixedSourceArrowsTarget (identityFunctorVertex C)) = f ▷ P ≫ R) :
    LeftExtensionCylinder.prismIn f ▷ P ≫ (leftProbe f (leftRowPackage f b R h)).val =
      leftRowPrismSwap C P ≫ rowArrowUnit b := by
  rw [leftRowPackage, Equiv.apply_symm_apply]
  unfold leftRowDesc
  rw [IsPushout.inl_desc]

@[reassoc]
theorem leftRowPackage_target {C D P : SSet.{u}} (f : C ⟶ D)
    (b : P ⟶ fixedSourceArrows (identityFunctorVertex C)) (R : D ⊗ P ⟶ C)
    (h : uncurry (b ≫ fixedSourceArrowsTarget (identityFunctorVertex C)) = f ▷ P ≫ R) :
    LeftExtensionCylinder.targetIn f ▷ P ≫ (leftProbe f (leftRowPackage f b R h)).val = R := by
  rw [leftRowPackage, Equiv.apply_symm_apply]
  unfold leftRowDesc
  rw [IsPushout.inr_desc]

private theorem leftRowPackage_atUnit {C D P : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (b : P ⟶ fixedSourceArrows (identityFunctorVertex C)) (R : D ⊗ P ⟶ C)
    (h : uncurry (b ≫ fixedSourceArrowsTarget (identityFunctorVertex C)) = f ▷ P ≫ R)
    (z : Pt ⟶ P) (η : AdjunctionUnitTransformation f g)
    (hu : rowVertex C z ≫ rowPrismSwap C P ≫ rowArrowUnit b = η.h)
    (hr : D ◁ z ≫ R = fst D Pt ≫ g) :
    SSet.yonedaEquiv (z ≫ leftRowPackage f b R h) = leftUnitVertex η := by
  rw [leftUnitVertex_eq_fixedRestrictionVertex]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply (leftProbe f).injective
  apply Subtype.ext
  rw [fixedRestrictionHomEquiv_naturality]
  dsimp only [leftProbe]
  rw [fixedRestrictionVertex_spec]
  apply (leftRowParamPushout f).hom_ext
  · rw [← whisker_exchange_assoc, leftRowPackage_prism,
      ← rowVertex_leftRowPrismSwap_assoc, hu, whiskerRight_fst_assoc,
      leftUnitExtension, IsPushout.inl_desc]
  · rw [← whisker_exchange_assoc, leftRowPackage_target, hr, whiskerRight_fst_assoc,
      leftUnitExtension, IsPushout.inr_desc]

/-- Fill a row through the fixed left functor from the supplied universal unit.
Both the original right-family boundary and unit boundary are preserved. -/
theorem fillFixedLeftRow {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) (n : ℕ)
    (z : Pt ⟶ (boundary.{u} (n + 1)).toSSet) (hz : SSet.yonedaEquiv z = boundaryFirstVertex n)
    (b : (boundary.{u} (n + 1)).toSSet ⟶ fixedSourceArrows (identityFunctorVertex C))
    (R : D ⊗ (boundary.{u} (n + 1)).toSSet ⟶ C)
    (ht : uncurry (b ≫ fixedSourceArrowsTarget (identityFunctorVertex C)) =
      f ▷ (boundary (n + 1)).toSSet ≫ R)
    (hu : rowVertex C z ≫ rowPrismSwap C (boundary (n + 1)).toSSet ≫ rowArrowUnit b = η.h)
    (hr : D ◁ z ≫ R = fst D Pt ≫ g) :
    ∃ (R' : D ⊗ (Δ[n+1] : SSet.{u}) ⟶ C)
      (w : (Δ[n+1] : SSet.{u}) ⟶ fixedSourceArrows (identityFunctorVertex C)),
      D ◁ (boundary (n+1)).ι ≫ R' = R ∧
      (boundary (n+1)).ι ≫ w = b ∧
      uncurry (w ≫ fixedSourceArrowsTarget (identityFunctorVertex C)) =
        f ▷ (Δ[n+1] : SSet.{u}) ≫ R' := by
  let P := (Δ[n+1] : SSet.{u})
  let i := (boundary.{u} (n+1)).ι
  let a := leftRowPackage f b R ht
  have ha : a.app _ (boundaryFirstVertex n) = leftUnitVertex η := by
    rw [← hz, ← SSet.yonedaEquiv_comp]
    exact leftRowPackage_atUnit b R ht z η hu hr
  obtain ⟨u, huv⟩ := fillLeftUnitRow η (isInitial_leftUnitVertex η hη) n a ha
  let v := (leftProbe f u).val
  let R' := (LeftExtensionCylinder.targetIn f ▷ P) ≫ v
  let U := leftRowPrismUnswap C P ≫ (LeftExtensionCylinder.prismIn f ▷ P) ≫ v
  have hv : LeftExtensionCylinder.sourceIn f ▷ P ≫ v = fst C P ≫ 𝟙 C :=
    (leftProbe f u).property
  have hSwap (k : Fin 2) :
      leftCylinderEndpoint k (C ⊗ P) ≫ leftRowPrismUnswap C P =
        IntervalCorrespondence.intervalFace C k ▷ P := by
    rw [← leftRowPrismSwap_face, Category.assoc, leftRowPrismSwap_unswap, Category.comp_id]
  have hU : leftCylinderEndpoint 0 (C ⊗ P) ≫ U = fst C P := by
    dsimp only [U]
    rw [← Category.assoc, hSwap, ← Category.assoc, ← comp_whiskerRight]
    exact hv.trans (Category.comp_id _)
  obtain ⟨w, hw⟩ := exists_rowArrowUnit U hU
  have hV : LeftExtensionCylinder f ◁ i ≫ v = (leftProbe f a).val := by
    rw [← fixedRestrictionHomEquiv_naturality]
    exact congrArg (fun b ↦ (leftProbe f b).val) huv
  refine ⟨R', w, ?_, ?_, ?_⟩
  · dsimp only [R']
    rw [whisker_exchange_assoc, hV]
    exact leftRowPackage_target f b R ht
  · apply rowArrowUnit_injective
    rw [rowArrowUnit_natural, hw]
    have hMap : Interval ◁ (C ◁ i) ≫ leftRowPrismUnswap C P =
        leftRowPrismUnswap C (boundary (n+1)).toSSet ≫ (C ⊗ Interval) ◁ i := by
      calc
        _ = leftRowPrismUnswap C (boundary (n+1)).toSSet ≫
            (leftRowPrismSwap C (boundary (n+1)).toSSet ≫ Interval ◁ (C ◁ i)) ≫
              leftRowPrismUnswap C P := by
          simp only [Category.assoc, leftRowPrismUnswap_swap_assoc]
        _ = _ := by
          rw [leftRowPrismSwap_natural]
          simp only [Category.assoc, P, leftRowPrismSwap_unswap, Category.comp_id]
    dsimp only [U]
    rw [reassoc_of% hMap, whisker_exchange_assoc, hV]
    exact (congrArg (leftRowPrismUnswap C (boundary (n+1)).toSSet ≫ ·)
      (leftRowPackage_prism f b R ht)).trans
      (leftRowPrismUnswap_swap_assoc _ _ _)
  · rw [← rowArrowUnit_one, hw]
    dsimp only [U, R']
    rw [← Category.assoc, hSwap, ← Category.assoc,
      show IntervalCorrespondence.intervalFace C 1 = (SSet.ι₁ : C ⟶ C ⊗ Interval) from rfl,
      (leftRowParamPushout f).w, Category.assoc]


end
end HigherToposTheory.AdjointFunctorCategories
