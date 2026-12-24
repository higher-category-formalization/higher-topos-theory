module

public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SmallUniversalColimits

import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter5.RightFibrationColimits
import HigherToposTheory.Chapter6.LeftExactAt
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SlicePullbacks
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.UniversalColimitsLocalization

/-!
# Semitopoi and stability of semitopoi under slicing

Formalization of [HTT Definition 6.2.3.1 and Remark 6.2.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=604)
(April 9, 2017, printed p. 586, PDF p. 604):

- **Definition 6.2.3.1 (`IsSemitopos`)**: An ∞-category `X` (in ambient simplicial-set universe `v`,
  at smallness universe `u`) is a *semitopos* if:
  1. `X` is presentable (`IsPresentableQuasicategory.{u, v} X`),
  2. `u`-small colimits in `X` are universal (`HasSmallUniversalColimits.{v, u} X`), and
  3. for every morphism `f : U → X`, the underlying groupoid of every Čech nerve `V` of `f` is
     effective (`IsEffectiveGroupoid V.forget`).
- **Right-fibration creation/reflection lemmas**: Every right fibration `F : C ⟶ D` between
  quasicategories preserves and reflects pullback squares (`IsRightFibration.isLimitDiagram_iff_comp_horn₂₂`,
  `IsRightFibration.isLimitDiagram_iff_comp_faceCospan`), Cartesian transformations
  (`IsRightFibration.isCartesianTransformation_iff_comp`), and Čech nerves
  (`IsRightFibration.isCechNerve_iff_comp`).
- **Slice stability of clauses (2) and (3)**:
  - `HasSmallUniversalColimits.simplicialOvercategory`: if `X` admits `u`-small colimits and
    `u`-small colimits in `X` are universal, then `u`-small colimits in `X_{/p}` are universal.
  - `effectiveCechNerves_simplicialOvercategory`: if `X` admits `N(Δ)ᵒᵖ`-indexed colimits and every
    Čech nerve in `X` has an effective underlying groupoid, then the same holds in `X_{/p}`.
- **Remark 6.2.3.3 (`IsSemitopos.simplicialOvercategory`, `IsSemitopos.simplicialOvercategory_of_point`)**:
  If `X` is a semitopos and `x` is any object of `X`, then the overcategory `X_{/x}` is also a
  semitopos.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint arrowEndpoint_postcomp suffixPointJoinBoundaryIso)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Definition 6.2.3.1: Semitopoi -/

/-- **HTT Definition 6.2.3.1.** An ∞-category `X : SSet.{v}` is a *semitopos* (at smallness
universe `u`) if:
1. `X` is presentable (`IsPresentableQuasicategory.{u, v} X`),
2. `u`-small colimits in `X` are universal (`HasSmallUniversalColimits.{v, u} X`), and
3. for every morphism `f` in `X`, the underlying groupoid of every Čech nerve `V` of `f` is
   effective (`IsEffectiveGroupoid V.forget`). -/
structure IsSemitopos (X : SSet.{v}) : Prop where
  /-- (1) The ∞-category `X` is presentable. -/
  isPresentable : IsPresentableQuasicategory.{u, v} X
  /-- (2) Small colimits in `X` are universal. -/
  hasSmallUniversalColimits : HasSmallUniversalColimits.{v, u} X
  /-- (3) For every morphism `f`, the underlying groupoid of its Čech nerve is effective. -/
  effectiveCechNerves :
    ∀ {a b : X _⦋0⦌} (f : SSet.Edge a b) (V : AugmentedSimplicialObjectIn X),
      IsCechNerveOf V f → IsEffectiveGroupoid V.forget

/-- In a semitopos, every Čech nerve has an effective underlying groupoid. -/
theorem IsSemitopos.isEffectiveGroupoid_of_isCechNerve {X : SSet.{v}}
    (hX : IsSemitopos.{u, v} X) {V : AugmentedSimplicialObjectIn X} (hV : IsCechNerve V) :
    IsEffectiveGroupoid V.forget :=
  hX.effectiveCechNerves (SSet.Edge.mk' (V.app (op ⦋1⦌) augmentationEdge)) V ⟨hV, rfl⟩

/-- Equivalent formulation of `IsSemitopos` quantifying directly over all Čech nerves `V`. -/
theorem isSemitopos_iff {X : SSet.{v}} :
    IsSemitopos.{u, v} X ↔
      IsPresentableQuasicategory.{u, v} X ∧
      HasSmallUniversalColimits.{v, u} X ∧
      ∀ V : AugmentedSimplicialObjectIn X, IsCechNerve V → IsEffectiveGroupoid V.forget :=
  ⟨fun hX ↦ ⟨hX.isPresentable, hX.hasSmallUniversalColimits,
      fun _ hV ↦ hX.isEffectiveGroupoid_of_isCechNerve hV⟩,
    fun ⟨hP, hU, hE⟩ ↦ ⟨hP, hU, fun _ V hV ↦ hE V hV.1⟩⟩

/-- Every semitopos admits `u`-small colimits. -/
theorem IsSemitopos.admitsSmallColimits {X : SSet.{v}} (hX : IsSemitopos.{u, v} X) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} X :=
  hX.isPresentable.2

/-- Every semitopos admits pullbacks (`IsCartesianFibration (arrowEndpoint X 1)`). -/
theorem IsSemitopos.isCartesianFibration_arrowTarget {X : SSet.{v}} (hX : IsSemitopos.{u, v} X) :
    IsCartesianFibration (arrowEndpoint X 1) := by
  let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{v}) := fun _ ↦ inferInstance
  exact (hX.hasSmallUniversalColimits (Δ[0] : SSet.{v})).1

/-! ### Right fibrations, pullback squares, Cartesian transformations, and Čech nerves -/

private theorem isFinal_iff_of_iso {X Y : SSet.{v}} (e : X ≅ Y) (x : X _⦋0⦌) :
    IsFinal Y (e.hom.app (op ⦋0⦌) x) ↔ IsFinal X x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso e⟩
  have h' := h.map_iso e.symm
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
  change e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x at he
  rwa [Iso.symm_hom, he] at h'

/-- Reindexing a limit cone along an isomorphism of diagram shapes preserves and reflects
`IsLimitDiagram`. -/
private theorem isLimitDiagram_iff_of_shapeIso {K K' C : SSet.{v}} (e : K' ≅ K)
    (q : simplicialJoin (Δ[0] : SSet.{v}) K ⟶ C) :
    IsLimitDiagram q ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.hom) ≫ q) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{v}) K ≫ q
  let g := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.hom) ≫ q
  have hbase : simplicialJoinInr (Δ[0] : SSet.{v}) K' ≫ g = e.hom ≫ p := by
    dsimp only [g, p]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  have := isIso_simplicialOvercategoryRestrict e.hom p
  let R := asIso (simplicialOvercategoryRestrict (p := p) (r := e.hom ≫ p) e.hom rfl)
  let c : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hRc : (simplicialOvercategoryVertexEquiv (e.hom ≫ p) (R.hom.app (op ⦋0⦌) c)).val = g := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp]
    change (simplicialOvercategoryHomEquiv (e.hom ≫ p) Δ[0]
      (SSet.yonedaEquiv.symm c ≫ simplicialOvercategoryRestrict e.hom rfl)).val = g
    rw [simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply]
  have hc : (simplicialOvercategoryVertexEquiv p c).val = q := by
    dsimp only [c]; rw [Equiv.apply_symm_apply]
  have h1 : IsLimitDiagram q ↔ IsFinal (simplicialOvercategory p) c := by
    rw [← hc, ← isInfinityLimit_iff_isLimitDiagram p c]
    rfl
  have h2 : IsLimitDiagram g ↔ IsFinal (simplicialOvercategory (e.hom ≫ p)) (R.hom.app (op ⦋0⦌) c) := by
    rw [← hRc, ← isInfinityLimit_iff_isLimitDiagram (e.hom ≫ p) (R.hom.app (op ⦋0⦌) c)]
    rfl
  rw [h1, h2]
  exact (isFinal_iff_of_iso R c).symm

/-- A right fibration between quasicategories preserves and reflects pullback cones over `Λ[2, 2]`. -/
theorem IsRightFibration.isLimitDiagram_iff_comp_horn₂₂
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : IsRightFibration F)
    (q : simplicialJoin (Δ[0] : SSet.{v}) (Λ[2, 2] : SSet.{v}) ⟶ C) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ F) := by
  let e := suffixPointJoinBoundaryIso.{v} 0
  calc
    IsLimitDiagram q ↔
        IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.hom) ≫ q) :=
      isLimitDiagram_iff_of_shapeIso e q
    _ ↔ IsLimitDiagram
        ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.hom) ≫ q) ≫ F) :=
      hF.isLimitDiagram_iff_comp_rightCone _
    _ ↔ IsLimitDiagram (q ≫ F) := by
      rw [Category.assoc]
      exact (isLimitDiagram_iff_of_shapeIso e (q ≫ F)).symm

open SimplicialObjectRestriction in
/-- A right fibration between quasicategories preserves and reflects pullback cones over
`nerve FaceCospan`. -/
theorem IsRightFibration.isLimitDiagram_iff_comp_faceCospan
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : IsRightFibration F)
    (q : simplicialJoin (Δ[0] : SSet.{v}) (nerve FaceCospan.{v}) ⟶ C) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ F) := by
  let e := suffixPointJoinBoundaryIso.{v} 0 ≪≫ nerveFaceCospanIsoHorn.symm
  calc
    IsLimitDiagram q ↔
        IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.hom) ≫ q) :=
      isLimitDiagram_iff_of_shapeIso e q
    _ ↔ IsLimitDiagram
        ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.hom) ≫ q) ≫ F) :=
      hF.isLimitDiagram_iff_comp_rightCone _
    _ ↔ IsLimitDiagram (q ≫ F) := by
      rw [Category.assoc]
      exact (isLimitDiagram_iff_of_shapeIso e (q ≫ F)).symm

private theorem arrowCoherentSquare_postcomp' {C D : SSet.{v}} (F : C ⟶ D)
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C) :
    arrowCoherentSquare (e ≫ (ihom (Δ[1] : SSet.{v})).map F) = arrowCoherentSquare e ≫ F := by
  simp only [arrowCoherentSquare_eq, MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- A right fibration between quasicategories preserves and reflects Cartesian transformations. -/
theorem IsRightFibration.isCartesianTransformation_iff_comp
    {K C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : IsRightFibration F)
    (α : K ⟶ (ihom (Δ[1] : SSet.{v})).obj C) :
    IsCartesianTransformation α ↔ IsCartesianTransformation (α ≫ (ihom (Δ[1] : SSet.{v})).map F) := by
  refine forall_congr' fun e ↦ ?_
  rw [← Category.assoc, arrowCoherentSquare_postcomp']
  exact hF.isLimitDiagram_iff_comp_horn₂₂ (arrowCoherentSquare (e ≫ α))

open SimplicialObjectRestriction in
/-- A right fibration between quasicategories preserves and reflects Čech nerves. -/
theorem IsRightFibration.isCechNerve_iff_comp
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : IsRightFibration F)
    (V : AugmentedSimplicialObjectIn C) :
    IsCechNerve V ↔ IsCechNerve (V ≫ F) := by
  have hforget : AugmentedSimplicialObjectIn.forget (V ≫ F) = V.forget ≫ F := by
    rw [AugmentedSimplicialObjectIn.forget_eq, AugmentedSimplicialObjectIn.forget_eq, Category.assoc]
  rw [isCechNerve_iff, isCechNerve_iff, hforget, augmentationPullbackSquare_comp]
  simp only [IsGroupoidObject, faceSquareDiagram_comp, ← hF.isLimitDiagram_iff_comp_faceCospan]

/-! ### Stability of universal small colimits and effective Čech nerves under slicing -/

private theorem exists_isInfinityColimit_of_admitsSmallColimits {C : SSet.{v}}
    (hC : PresheafAmbient.AdmitsSmallColimits.{u, v} C)
    (K : SSet.{v}) [FunctorToTypes.Small.{u} K] (d : K ⟶ C) :
    ∃ c, IsInfinityColimit d c := by
  obtain ⟨q, hq, hc⟩ := hC d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- **Stability of universal small colimits under slicing.** If `X` is a quasicategory admitting
`u`-small colimits and `u`-small colimits in `X` are universal, then `u`-small colimits in the
overcategory `X_{/p}` are also universal. -/
theorem HasSmallUniversalColimits.simplicialOvercategory {X : SSet.{v}} [X.Quasicategory]
    (hCol : PresheafAmbient.AdmitsSmallColimits.{u, v} X)
    (hUniv : HasSmallUniversalColimits.{v, u} X) (p : (Δ[0] : SSet.{v}) ⟶ X) :
    HasSmallUniversalColimits.{v, u} (HigherToposTheory.simplicialOvercategory p) := by
  let D := HigherToposTheory.simplicialOvercategory p
  let : D.Quasicategory := quasicategory_simplicialOvercategory p
  let π := simplicialOvercategoryProjection p
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection p
  have hpX : IsCartesianFibration (arrowEndpoint X 1) := by
    let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{v}) := fun _ ↦ inferInstance
    exact (hUniv (Δ[0] : SSet.{v})).1
  have hpEq : p = SSet.const (SSet.yonedaEquiv p) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hpD : IsCartesianFibration (arrowEndpoint D 1) := by
    dsimp only [D]
    rw [hpEq]
    exact isCartesianFibration_arrowTarget_simplicialOvercategory hpX (SSet.yonedaEquiv p)
  have hColX : ∀ (K : SSet.{v}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ c, IsInfinityColimit d c :=
    exists_isInfinityColimit_of_admitsSmallColimits hCol
  have hColD : ∀ (K : SSet.{v}) [FunctorToTypes.Small.{u} K] (d : K ⟶ D),
      ∃ c, IsInfinityColimit d c :=
    exists_isInfinityColimit_of_admitsSmallColimits (admitsSmallColimits_simplicialOvercategory hCol p)
  have hCritX := ((hasSmallUniversalColimits_tfae hpX hColX).out 1 5).1 hUniv
  refine ((hasSmallUniversalColimits_tfae hpD hColD).out 1 5).2 fun K hKs α hα hCol1 ↦ ?_
  let : FunctorToTypes.Small.{u} K := hKs
  have hα' : IsCartesianTransformation (α ≫ (ihom (Δ[1] : SSet.{v})).map π) :=
    (hπ.isCartesianTransformation_iff_comp α).1 hα
  have hCol1π : IsColimitDiagram ((α ≫ arrowEndpoint D 1) ≫ π) :=
    (isColimitDiagram_iff_isColimitDiagram_comp_projection p (α ≫ arrowEndpoint D 1)
      (hColX K _)).1 hCol1
  have hEnd (i : Fin 2) :
      (α ≫ (ihom (Δ[1] : SSet.{v})).map π) ≫ arrowEndpoint X i = (α ≫ arrowEndpoint D i) ≫ π := by
    rw [Category.assoc, arrowEndpoint_postcomp, Category.assoc]
  have hCol0π : IsColimitDiagram ((α ≫ arrowEndpoint D 0) ≫ π) :=
    (congrArg IsColimitDiagram (hEnd 0)).mp
      (hCritX K (α ≫ (ihom (Δ[1] : SSet.{v})).map π) hα'
        ((congrArg IsColimitDiagram (hEnd 1)).mpr hCol1π))
  exact isColimitDiagram_of_isColimitDiagram_comp_projection p (α ≫ arrowEndpoint D 0) hCol0π

/-- `(simplexCategoryNerve.{v}).op` is degreewise `u`-small for every universe `u`. -/
private instance small_simplexCategoryNerve_op :
    FunctorToTypes.Small.{u} (simplexCategoryNerve.{v}).op := by
  intro d
  obtain ⟨⟨n⟩⟩ := d
  let r : AsSmall.{v} SimplexCategory ⥤ SimplexCategory := AsSmall.down
  let s : SimplexCategory ⥤ AsSmall.{v} SimplexCategory := AsSmall.up
  refine small_of_injective (β := ULift.{u} (ComposableArrows SimplexCategory n))
    (f := fun z ↦ ULift.up ((SSet.opObjEquiv z : ComposableArrows (AsSmall.{v} SimplexCategory) n) ⋙ r))
    fun z z' h ↦ ?_
  apply SSet.opObjEquiv.injective
  have h' : (SSet.opObjEquiv z : ComposableArrows (AsSmall.{v} SimplexCategory) n) ⋙ r =
      (SSet.opObjEquiv z' : ComposableArrows (AsSmall.{v} SimplexCategory) n) ⋙ r :=
    congrArg ULift.down h
  exact congrArg (· ⋙ s) h'

/-- **Stability of effective Čech nerves under slicing.** If `X` is a quasicategory admitting
`N(Δ)ᵒᵖ`-indexed colimits in which every Čech nerve has an effective underlying groupoid, then the
same holds in every overcategory `X_{/p}`. -/
theorem effectiveCechNerves_simplicialOvercategory {X : SSet.{v}} [X.Quasicategory]
    (hCol : ∀ d : (simplexCategoryNerve.{v}).op ⟶ X,
      ∃ c : simplicialRightCone (simplexCategoryNerve.{v}).op ⟶ X,
        simplicialRightConeDiagram.app _ ≫ c = d ∧ IsColimitDiagram c)
    (hEff : ∀ {a b : X _⦋0⦌} (f : SSet.Edge a b) (V : AugmentedSimplicialObjectIn X),
      IsCechNerveOf V f → IsEffectiveGroupoid V.forget)
    (p : (Δ[0] : SSet.{v}) ⟶ X)
    {a b : (HigherToposTheory.simplicialOvercategory p) _⦋0⦌}
    (f : SSet.Edge a b)
    (V : AugmentedSimplicialObjectIn (HigherToposTheory.simplicialOvercategory p))
    (hV : IsCechNerveOf V f) :
    IsEffectiveGroupoid V.forget := by
  let D := HigherToposTheory.simplicialOvercategory p
  let : D.Quasicategory := quasicategory_simplicialOvercategory p
  let π := simplicialOvercategoryProjection p
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection p
  have hCechX : IsCechNerve (V ≫ π) := (hπ.isCechNerve_iff_comp V).1 hV.1
  have hEffX : IsEffectiveGroupoid (AugmentedSimplicialObjectIn.forget (V ≫ π)) :=
    hEff (SSet.Edge.mk' ((V ≫ π).app (op ⦋1⦌) augmentationEdge)) (V ≫ π) ⟨hCechX, rfl⟩
  obtain ⟨W₀, ⟨hW₀forget, hW₀colim⟩, hW₀cech⟩ := hEffX
  have hForgetComp : AugmentedSimplicialObjectIn.forget (V ≫ π) = V.forget ≫ π := by
    rw [AugmentedSimplicialObjectIn.forget_eq, AugmentedSimplicialObjectIn.forget_eq, Category.assoc]
  -- Build a colimit cone `cD` of `V.forget` in `D` preserved by `π` (HTT Proposition 1.2.13.8(1)).
  have hColX : ∀ d : (simplexCategoryNerve.{v}).op ⟶ X, ∃ c, IsInfinityColimit d c := fun d ↦ by
    obtain ⟨q, hq, hc⟩ := hCol d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  obtain ⟨cD, hcDbase, hcDcolim, hcDπcolim⟩ :=
    exists_isColimitDiagram_of_exists_isInfinityColimit_postcomp p V.forget (hColX (V.forget ≫ π))
  -- Lift the colimit cone `augmentedSimplicialObjectConeEquiv X W₀` along the right fibration `π`.
  let cW₀ := augmentedSimplicialObjectConeEquiv X W₀
  have hcW₀base :
      simplicialRightConeDiagram.app _ ≫ cW₀ = (simplicialRightConeDiagram.app _ ≫ cD) ≫ π := by
    change simplicialJoinInl _ _ ≫ cW₀ = (simplicialJoinInl _ _ ≫ cD) ≫ π
    rw [hcDbase, ← hForgetComp, ← hW₀forget]
    exact augmentedSimplicialObjectConeEquiv_inl W₀
  obtain ⟨l, hlbase, hlπ, hlcolim⟩ :=
    exists_isColimitDiagram_lift_of_isRightFibration hπ hcDcolim hcDπcolim hW₀colim hcW₀base
  let W : AugmentedSimplicialObjectIn D := (augmentedSimplicialObjectConeEquiv D).symm l
  have hWcone : augmentedSimplicialObjectConeEquiv D W = l :=
    Equiv.apply_symm_apply _ _
  have hWforget : W.forget = V.forget := by
    rw [← augmentedSimplicialObjectConeEquiv_inl W, hWcone]
    exact hlbase.trans hcDbase
  have hWπ : W ≫ π = W₀ := by
    apply (augmentedSimplicialObjectConeEquiv X).injective
    rw [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc,
      ← augmentedSimplicialObjectConeEquiv_apply W, hWcone]
    exact hlπ
  exact ⟨W, ⟨hWforget, hWcone.symm ▸ hlcolim⟩, (hπ.isCechNerve_iff_comp W).2 (hWπ.symm ▸ hW₀cech)⟩

/-! ### Remark 6.2.3.3: Slices of semitopoi are semitopoi -/

/-- **HTT Remark 6.2.3.3 (point map form).** If `X` is a semitopos and `p : Δ[0] ⟶ X` is any
vertex, then the overcategory `X_{/p}` is also a semitopos. -/
theorem IsSemitopos.simplicialOvercategory_of_point {X : SSet.{v}} [X.Quasicategory]
    (hX : IsSemitopos.{u, v} X) (p : (Δ[0] : SSet.{v}) ⟶ X) :
    IsSemitopos.{u, v} (HigherToposTheory.simplicialOvercategory p) where
  isPresentable := hX.isPresentable.simplicialOvercategory p
  hasSmallUniversalColimits :=
    hX.hasSmallUniversalColimits.simplicialOvercategory hX.isPresentable.2 p
  effectiveCechNerves :=
    effectiveCechNerves_simplicialOvercategory
      (fun d ↦ hX.isPresentable.2 (K := (simplexCategoryNerve.{v}).op) d)
      hX.effectiveCechNerves p

/-- **HTT Remark 6.2.3.3.** If `X` is a semitopos and `x` is any object of `X`, then the
overcategory `X_{/x}` is also a semitopos. -/
theorem IsSemitopos.simplicialOvercategory {X : SSet.{v}} [X.Quasicategory]
    (hX : IsSemitopos.{u, v} X) (x : X _⦋0⦌) :
    IsSemitopos.{u, v}
      (HigherToposTheory.simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ X)) :=
  hX.simplicialOvercategory_of_point (SSet.const x)

end

end HigherToposTheory
