module

public import HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
public import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory CartesianIntervalCorrespondence IntervalCorrespondence
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I := (Δ[1] : SSet.{u})
private abbrev J := (Δ[2] : SSet.{u})

private theorem front_color {C : SSet.{u}} :
    C ◁ stdSimplex.δ (2 : Fin 3) ≫ snd C J ≫ stdSimplex.σ (0 : Fin 2) = color (C ⊗ I) 0 := by
  rw [whiskerLeft_snd_assoc, stdSimplex_δ_two_comp_σ_zero, stdSimplex.δ_one_eq_const, SSet.comp_const]
  rfl

private theorem back_color {C : SSet.{u}} :
    C ◁ stdSimplex.δ (0 : Fin 3) ≫ snd C J ≫ stdSimplex.σ (0 : Fin 2) = snd C I := by
  rw [whiskerLeft_snd_assoc, stdSimplex_δ_zero_comp_σ_zero, Category.comp_id]

private theorem long_color {C : SSet.{u}} :
    C ◁ stdSimplex.δ (1 : Fin 3) ≫ snd C J ≫ stdSimplex.σ (0 : Fin 2) = snd C I := by
  rw [whiskerLeft_snd_assoc, stdSimplex_δ_one_comp_σ_zero, Category.comp_id]

private theorem final_triangle_color {C : SSet.{u}} :
    (colored (Over.mk (snd C J ≫ stdSimplex.σ (0 : Fin 2)))).ι ≫
        snd C J ≫ stdSimplex.σ (1 : Fin 2) = color _ 1 := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  have hz := (stdSimplex.mem_face_iff _ _).1 z.2
  apply stdSimplex.ext
  intro i
  have hi : (SimplexCategory.σ (0 : Fin 2)).toOrderHom (z.1.2 i) = 1 := by
    have hh := hz i
    rw [Finset.mem_singleton] at hh
    exact hh
  have hz2 : z.1.2 i = 2 := by
    generalize z.1.2 i = j at hi ⊢
    fin_cases j <;> first | rfl | contradiction
  change (SimplexCategory.σ (1 : Fin 2)).toOrderHom (z.1.2 i) = 1
  rw [hz2]
  rfl

private def strictUnitTriangleOver {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    Over.mk (snd C J ≫ stdSimplex.σ (0 : Fin 2)) ⟶ totalOver g :=
  (probeEquiv g _).symm
    { base := (C ◁ stdSimplex.σ (1 : Fin 2)) ≫ η.h
      label := (colored _).ι ≫ fst C J ≫ f
      comm := by
        have h : (colored (Over.mk (snd C J ≫ stdSimplex.σ (0 : Fin 2)))).ι ≫
            C ◁ stdSimplex.σ (1 : Fin 2) =
            (colored _).ι ≫ fst C J ≫ intervalFace C 1 := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [intervalFace]
          · simpa only [Category.assoc, whiskerLeft_snd, intervalFace, lift_snd, SSet.comp_const]
              using (final_triangle_color (C := C))
        rw [← Category.assoc, h, Category.assoc, Category.assoc]
        exact congrArg (fun k : C ⟶ C ↦
          (colored (Over.mk (snd C J ≫ stdSimplex.σ (0 : Fin 2)))).ι ≫ fst C J ≫ k) η.h₁ }

private theorem strictUnitTriangleOver_face {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) :
    C ◁ stdSimplex.δ (2 : Fin 3) ≫ (strictUnitTriangleOver η).left =
        η.h ≫ (correspondence g).sourceInclusion ∧
    C ◁ stdSimplex.δ (0 : Fin 3) ≫ (strictUnitTriangleOver η).left =
        (f ▷ I) ≫ (associatedRightCylinder g).hom := by
  have hp : probeEquiv g _ (strictUnitTriangleOver η) = _ := Equiv.apply_symm_apply _ _
  constructor
  · let a : constantProbe (C ⊗ I) 0 ⟶ Over.mk (snd C J ≫ stdSimplex.σ (0 : Fin 2)) :=
      Over.homMk (C ◁ stdSimplex.δ (2 : Fin 3)) front_color
    have h : a ≫ strictUnitTriangleOver η = constantProbeMap η.h 0 ≫ sourceOver g := by
      apply probeEquiv_ext g
      · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, hp, probeEquiv_sourceOver]
        change (C ◁ stdSimplex.δ (2 : Fin 3)) ≫ (C ◁ stdSimplex.σ (1 : Fin 2)) ≫ η.h = η.h ≫ 𝟙 C
        rw [← whiskerLeft_comp_assoc, show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          𝟙 I from CosimplicialObject.δ_comp_σ_succ (i := (1 : Fin 2)) stdSimplex, whiskerLeft_id, Category.id_comp, Category.comp_id]
      · exact ((colored_zero (C ⊗ I)).symm ▸ Subcomplex.isInitialBot).hom_ext _ _
    exact congrArg Over.Hom.left h
  · let a : prism C ⟶ Over.mk (snd C J ≫ stdSimplex.σ (0 : Fin 2)) :=
      Over.homMk (C ◁ stdSimplex.δ (0 : Fin 3)) back_color
    let b : prism C ⟶ prism D := Over.homMk (f ▷ I) (whiskerRight_snd _ _)
    have h : a ≫ strictUnitTriangleOver η = b ≫ cylinderOver g := by
      apply probeEquiv_ext g
      · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, hp, cylinderOver_base]
        change (C ◁ stdSimplex.δ (0 : Fin 3)) ≫ (C ◁ stdSimplex.σ (1 : Fin 2)) ≫ η.h =
          (f ▷ I) ≫ fst D I ≫ g
        rw [← whiskerLeft_comp_assoc, show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          color I 1 from by
            apply SSet.yonedaEquiv.injective
            apply (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective
            decide, whiskerRight_fst_assoc]
        have h1 : C ◁ color I 1 = fst C I ≫ intervalFace C 1 := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [intervalFace, SSet.comp_const]
        rw [h1, Category.assoc, (show intervalFace C 1 ≫ η.h = f ≫ g from η.h₁)]
      · rw [probeEquiv_precomp_label, probeEquiv_precomp_label, hp, cylinderOver_label,
          coloredMap_ι_assoc, coloredMap_ι_assoc]
        change (colored (prism C)).ι ≫ (C ◁ stdSimplex.δ (0 : Fin 3)) ≫ fst C J ≫ f =
          (colored (prism C)).ι ≫ (f ▷ I) ≫ fst D I
        rw [whiskerLeft_fst_assoc, whiskerRight_fst]
    exact congrArg Over.Hom.left h

public theorem exists_strict_unitCylinder {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) :
    ∃ F : (correspondence g).Cylinder (correspondence g).sourceInclusion
          (f ≫ (correspondence g).targetInclusion),
      F.hom ≫ sourceCoordinate g = η.h ∧
      (η.IsUnit → ∀ x, HigherToposTheory.IsCocartesianEdge (correspondence g).projection
        (intervalEdge x ≫ F.hom)) := by
  let T := (strictUnitTriangleOver η).left
  obtain ⟨h₂, h₀⟩ := strictUnitTriangleOver_face η
  let F : (correspondence g).Cylinder (correspondence g).sourceInclusion
        (f ≫ (correspondence g).targetInclusion) :=
    { hom := C ◁ stdSimplex.δ (1 : Fin 3) ≫ T
      over := by
        rw [Category.assoc, show T ≫ (correspondence g).projection =
            snd C J ≫ stdSimplex.σ (0 : Fin 2) from Over.w _]
        exact long_color
      atSource := by
        have h : intervalFace C 0 ≫ C ◁ stdSimplex.δ (1 : Fin 3) =
            intervalFace C 0 ≫ C ◁ stdSimplex.δ (2 : Fin 3) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [intervalFace]
          · simp only [Category.assoc, whiskerLeft_snd, intervalFace, lift_snd_assoc, SSet.const_comp]
            rfl
        rw [← Category.assoc, h, Category.assoc, h₂, ← Category.assoc, (show intervalFace C 0 ≫ η.h = 𝟙 C from η.h₀), Category.id_comp]
      atTarget := by
        have h : intervalFace C 1 ≫ C ◁ stdSimplex.δ (1 : Fin 3) =
            intervalFace C 1 ≫ C ◁ stdSimplex.δ (0 : Fin 3) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [intervalFace]
          · simp only [Category.assoc, whiskerLeft_snd, intervalFace, lift_snd_assoc, SSet.const_comp]
            rfl
        rw [← Category.assoc, h, Category.assoc, h₀, ← Category.assoc]
        have hf : intervalFace C 1 ≫ f ▷ I = f ≫ intervalFace D 1 := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [intervalFace, SSet.comp_const]
        rw [hf, Category.assoc, (associatedRightCylinder g).atTarget] }
  refine ⟨F, ?_, (isUnit_iff_cylinderComponent_isCocartesian η F T h₂ h₀ rfl).1⟩
  change C ◁ stdSimplex.δ (1 : Fin 3) ≫ T ≫ sourceCoordinate g = η.h
  have hc : T ≫ sourceCoordinate g = C ◁ stdSimplex.σ (1 : Fin 2) ≫ η.h := by
    dsimp only [T]
    rw [← probeEquiv_base_eq_comp_sourceCoordinate]
    simp only [strictUnitTriangleOver, Equiv.apply_symm_apply]
  rw [hc, ← whiskerLeft_comp_assoc,
    show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 I from
      CosimplicialObject.δ_comp_σ_self (i := (1 : Fin 2)) stdSimplex, whiskerLeft_id, Category.id_comp]

end

end HigherToposTheory.AdjointFunctorCategories
