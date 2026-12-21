module
public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
public import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
public import HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory SSet Opposite
open HigherToposTheory.CartesianIntervalCorrespondence
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "I₁" => (Δ[1] : SSet)
local notation "I₂" => (Δ[2] : SSet)

private abbrev tri (C : SSet.{u}) : Over (I₁ : SSet.{u}) :=
  Over.mk (snd C I₂ ≫ stdSimplex.σ (0 : Fin 2))

private theorem finalColor_last (i : Fin 3) :
    SimplexCategory.σ (0 : Fin 2) i = 1 → SimplexCategory.σ (1 : Fin 2) i = 1 := by
  fin_cases i <;> decide

private theorem coloredTriangle_restrict (C : SSet.{u}) :
    (colored (tri C)).ι ≫ C ◁ stdSimplex.σ (1 : Fin 2) =
      (colored (tri C)).ι ≫ fst C I₂ ≫ IntervalCorrespondence.intervalFace C 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simp only [Category.assoc, whiskerLeft_snd, IntervalCorrespondence.intervalFace, lift_snd,
      SSet.comp_const]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    have hx : (stdSimplex.σ (0 : Fin 2)).app (op ⦋n⦌) x.val.2 ∈
        (stdSimplex.face {1}).obj (op ⦋n⦌) := x.property
    have hj := (stdSimplex.mem_face_iff {1} _).1 hx j
    exact finalColor_last (stdSimplex.objEquiv x.val.2 j) (Finset.mem_singleton.1 hj)

private abbrev triangleBase {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) := C ◁ stdSimplex.σ (1 : Fin 2) ≫ η.h

private def unitTriangleOver {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) : tri C ⟶ totalOver g :=
  (probeEquiv g (tri C)).symm
    ⟨triangleBase η, (colored (tri C)).ι ≫ fst C I₂ ≫ f,
      by rw [triangleBase, ← Category.assoc, coloredTriangle_restrict,
        Category.assoc, Category.assoc, show IntervalCorrespondence.intervalFace C 1 ≫ η.h = f ≫ g from η.h₁,
        Category.assoc, Category.assoc]⟩

private theorem unitTriangleOver_base {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    (probeEquiv g (tri C) (unitTriangleOver η)).base = triangleBase η :=
  congrArg Probe.base (Equiv.apply_symm_apply _ _)

private theorem unitTriangleOver_label {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    (probeEquiv g (tri C) (unitTriangleOver η)).label =
      (colored (tri C)).ι ≫ fst C I₂ ≫ f :=
  congrArg Probe.label (Equiv.apply_symm_apply _ _)

private theorem delta_zero_sigma_one :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  apply stdSimplex_hom_ext_on_vertices
  intro x
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases j <;> rfl

private theorem delta_one_sigma_one :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = (𝟙 I₁) := by
  apply stdSimplex_hom_ext_on_vertices
  intro x
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases j <;> rfl

private theorem delta_two_sigma_one :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = (𝟙 I₁) := by
  apply stdSimplex_hom_ext_on_vertices
  intro x
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases j <;> rfl

private def triangleLast (C : SSet.{u}) : prism C ⟶ tri C :=
  Over.homMk (C ◁ stdSimplex.δ (0 : Fin 3)) (by
    change C ◁ stdSimplex.δ (0 : Fin 3) ≫ snd C I₂ ≫ stdSimplex.σ (0 : Fin 2) = _
    rw [← Category.assoc, whiskerLeft_snd, Category.assoc,
      stdSimplex_δ_zero_comp_σ_zero, Category.comp_id]
    rfl)

private def triangleMiddle (C : SSet.{u}) : prism C ⟶ tri C :=
  Over.homMk (C ◁ stdSimplex.δ (1 : Fin 3)) (by
    change C ◁ stdSimplex.δ (1 : Fin 3) ≫ snd C I₂ ≫ stdSimplex.σ (0 : Fin 2) = _
    rw [← Category.assoc, whiskerLeft_snd, Category.assoc,
      stdSimplex_δ_one_comp_σ_zero, Category.comp_id]
    rfl)

private def triangleFirst (C : SSet.{u}) : constantProbe (C ⊗ I₁) 0 ⟶ tri C :=
  Over.homMk (C ◁ stdSimplex.δ (2 : Fin 3)) (by
    change C ◁ stdSimplex.δ (2 : Fin 3) ≫ snd C I₂ ≫ stdSimplex.σ (0 : Fin 2) = _
    rw [← Category.assoc, whiskerLeft_snd, Category.assoc,
      stdSimplex_δ_two_comp_σ_zero, ← Category.assoc]
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rfl)

private theorem unitTriangleOver_last {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    triangleLast C ≫ unitTriangleOver η = Over.homMk (f ▷ I₁) (whiskerRight_snd _ _) ≫
      cylinderOver g := by
  apply probeEquiv_ext
  · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, unitTriangleOver_base,
      cylinderOver_base]
    change C ◁ stdSimplex.δ (0 : Fin 3) ≫ (C ◁ stdSimplex.σ (1 : Fin 2)) ≫ η.h =
      f ▷ I₁ ≫ fst D I₁ ≫ g
    rw [← whiskerLeft_comp_assoc, delta_zero_sigma_one, whiskerRight_fst_assoc]
    have h : C ◁ (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : I₁ ⟶ I₁) =
        fst C I₁ ≫ IntervalCorrespondence.intervalFace C 1 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
    rw [h, Category.assoc]
    exact congrArg (fst C I₁ ≫ ·) η.h₁
  · rw [probeEquiv_precomp_label, probeEquiv_precomp_label, unitTriangleOver_label,
      cylinderOver_label, coloredMap_ι_assoc, coloredMap_ι_assoc]
    change (colored (prism C)).ι ≫ (C ◁ stdSimplex.δ (0 : Fin 3)) ≫ fst C I₂ ≫ f =
      (colored (prism C)).ι ≫ (f ▷ I₁) ≫ fst D I₁
    rw [whiskerLeft_fst_assoc, whiskerRight_fst]

private theorem unitTriangleOver_first {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    triangleFirst C ≫ unitTriangleOver η = constantProbeMap η.h 0 ≫ sourceOver g := by
  apply probeEquiv_ext
  · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, unitTriangleOver_base,
      probeEquiv_sourceOver]
    change C ◁ stdSimplex.δ (2 : Fin 3) ≫ (C ◁ stdSimplex.σ (1 : Fin 2)) ≫ η.h = η.h ≫ 𝟙 C
    rw [← whiskerLeft_comp_assoc, delta_two_sigma_one, whiskerLeft_id, Category.id_comp,
      Category.comp_id]
  · exact ((colored_zero (C ⊗ I₁)).symm ▸ Subcomplex.isInitialBot (X := C ⊗ I₁)).hom_ext _ _

private def unitLeftOver {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) : prism C ⟶ totalOver g :=
  triangleMiddle C ≫ unitTriangleOver η

private theorem unitLeftOver_base {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    (probeEquiv g (prism C) (unitLeftOver η)).base = η.h := by
  rw [unitLeftOver, probeEquiv_precomp_base, unitTriangleOver_base]
  change C ◁ stdSimplex.δ (1 : Fin 3) ≫ (C ◁ stdSimplex.σ (1 : Fin 2)) ≫ η.h = η.h
  rw [← whiskerLeft_comp_assoc, delta_one_sigma_one, whiskerLeft_id, Category.id_comp]

private theorem unitLeftOver_label {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    (probeEquiv g (prism C) (unitLeftOver η)).label = (colored (prism C)).ι ≫ fst C I₁ ≫ f := by
  rw [unitLeftOver, probeEquiv_precomp_label, unitTriangleOver_label, ← Category.assoc,
    coloredMap_ι, Category.assoc]
  change (colored (prism C)).ι ≫ (C ◁ stdSimplex.δ (1 : Fin 3)) ≫ fst C I₂ ≫ f = _
  rw [whiskerLeft_fst_assoc]

private def prismFace (C : SSet.{u}) (i : Fin 2) : constantProbe C i ⟶ prism C :=
  Over.homMk (IntervalCorrespondence.intervalFace C i) (lift_snd _ _)

private theorem unitLeftOver_atSource {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    prismFace C 0 ≫ unitLeftOver η = sourceOver g := by
  apply probeEquiv_ext
  · rw [probeEquiv_precomp_base, unitLeftOver_base, probeEquiv_sourceOver]
    exact η.h₀
  · exact ((colored_zero C).symm ▸ Subcomplex.isInitialBot (X := C)).hom_ext _ _

private theorem unitLeftOver_atTarget {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    prismFace C 1 ≫ unitLeftOver η = constantProbeMap f 1 ≫ targetOver g := by
  apply probeEquiv_ext
  · rw [probeEquiv_precomp_base, unitLeftOver_base, probeEquiv_precomp_base,
      probeEquiv_targetOver]
    exact η.h₁
  · rw [probeEquiv_precomp_label, unitLeftOver_label, probeEquiv_precomp_label,
      probeEquiv_targetOver]
    change _ = coloredMap (constantProbeMap f 1) ≫ (colored (constantProbe D 1)).ι ≫ 𝟙 D
    rw [coloredMap_ι_assoc, coloredMap_ι_assoc]
    change (colored (constantProbe C 1)).ι ≫ IntervalCorrespondence.intervalFace C 1 ≫
      fst C I₁ ≫ f = (colored (constantProbe C 1)).ι ≫ f ≫ 𝟙 D
    simp only [IntervalCorrespondence.intervalFace, lift_fst_assoc, Category.comp_id]
    exact congrArg (fun h : C ⟶ D ↦ (colored (constantProbe C 1)).ι ≫ h) (Category.id_comp f)

private def strictUnitCylinder {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    (correspondence g).Cylinder (correspondence g).sourceInclusion
      (f ≫ (correspondence g).targetInclusion) where
  hom := (unitLeftOver η).left
  over := Over.w _
  atSource := congrArg Over.Hom.left (unitLeftOver_atSource η)
  atTarget := congrArg Over.Hom.left (unitLeftOver_atTarget η)

private theorem strictUnitCylinder_cocartesian {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) :
    ∀ x, IsCocartesianEdge (correspondence g).projection
      (IntervalCorrespondence.intervalEdge x ≫ (strictUnitCylinder η).hom) :=
  (isUnit_iff_cylinderComponent_isCocartesian η (strictUnitCylinder η) (unitTriangleOver η).left
    (congrArg Over.Hom.left (unitTriangleOver_first η))
    (congrArg Over.Hom.left (unitTriangleOver_last η)) rfl).1 hη

/-- The left extension cylinder of a given universal unit maps to the actual right adjoint
correspondence. The source coordinate of its prism is literally the given unit. -/
theorem exists_leftUnitCylinderComparison {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) :
    ∃ p : LeftExtensionCylinder f ⟶ (correspondence g).total,
      categoricalEquivalences p ∧
      LeftExtensionCylinder.sourceIn f ≫ p = (correspondence g).sourceInclusion ∧
      LeftExtensionCylinder.prismIn f ≫ p ≫ sourceCoordinate g = η.h ∧
      LeftExtensionCylinder.targetIn f ≫ p ≫ sourceCoordinate g = g := by
  let M := correspondence g
  let : InnerFibration M.projection := (isCartesianFibration_correspondence g).innerFibration
  have hF := strictUnitCylinder_cocartesian η hη
  have hCart := M.isCocartesianFibration_of_associatedLeft ⟨strictUnitCylinder η, hF⟩
  obtain ⟨p, hp, _, hprism, htarget⟩ := M.exists_categoricalCylinderComparison hCart
    (strictUnitCylinder η) hF
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · rw [LeftExtensionCylinder.sourceIn, Category.assoc, hprism]
    exact (strictUnitCylinder η).atSource
  · rw [← Category.assoc, hprism]
    exact (probeEquiv_base_eq_comp_sourceCoordinate g (unitLeftOver η)).symm.trans
      (unitLeftOver_base η)
  · rw [← Category.assoc, htarget, targetInclusion_sourceCoordinate]


end
end HigherToposTheory
