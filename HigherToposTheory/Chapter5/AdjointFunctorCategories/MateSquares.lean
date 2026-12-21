module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.MateTriangles
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.EdgeParameter

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift hom_ext lift_snd lift_snd_assoc)
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I : SSet.{u} := Δ[1]

private def collapse : I.{u} ⊗ I ⟶ (Δ[2] : SSet.{u}) where
  app n := TypeCat.ofHom fun p : I.{u}.obj n × I.{u}.obj n ↦
    stdSimplex.objMk
      ⟨fun i ↦ if (stdSimplex.asOrderHom p.2) i = 0 then 0 else ((stdSimplex.asOrderHom p.1) i).succ, by
        intro i j hij
        have hl := (stdSimplex.asOrderHom p.1).monotone hij
        have hr := (stdSimplex.asOrderHom p.2).monotone hij
        change (stdSimplex.asOrderHom p.1) i ≤ (stdSimplex.asOrderHom p.1) j at hl
        change (stdSimplex.asOrderHom p.2) i ≤ (stdSimplex.asOrderHom p.2) j at hr
        by_cases hi : (stdSimplex.asOrderHom p.2) i = 0
        · simp [hi]
        · have hj : (stdSimplex.asOrderHom p.2) j ≠ 0 := by
            intro hj
            rw [hj] at hr
            exact hi (Fin.le_zero_iff.1 hr)
          simpa only [hi, hj, ↓reduceIte] using (Fin.succ_le_succ_iff.2 hl)⟩
  naturality _ _ _ := by
    ext p
    apply stdSimplex.objEquiv.injective
    ext i
    rfl

private theorem collapse_top :
    IntervalCorrespondence.intervalFace I.{u} 1 ≫ collapse = stdSimplex.δ (0 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply (stdSimplex.objEquiv (n := ⦋2⦌) (m := op ⦋1⦌)).injective
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i <;> rfl

private theorem collapse_bottom :
    IntervalCorrespondence.intervalFace I.{u} 0 ≫ collapse =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
  apply SSet.yonedaEquiv.injective
  apply (stdSimplex.objEquiv (n := ⦋2⦌) (m := op ⦋1⦌)).injective
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i <;> rfl

private def vertical (i : Fin 2) : I.{u} ⟶ I ⊗ I :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

private theorem collapse_left : vertical.{u} 0 ≫ collapse = stdSimplex.δ (2 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply (stdSimplex.objEquiv (n := ⦋2⦌) (m := op ⦋1⦌)).injective
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i <;> rfl

private theorem collapse_right : vertical.{u} 1 ≫ collapse = stdSimplex.δ (1 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply (stdSimplex.objEquiv (n := ⦋2⦌) (m := op ⦋1⦌)).injective
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i <;> rfl

private def squareParameter (C : SSet.{u}) : (C ⊗ I) ⊗ I ⟶ C ⊗ (Δ[2] : SSet.{u}) :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ collapse)

private def square (C : SSet.{u}) {Y : SSet.{u}} (U : C ⊗ (Δ[2] : SSet.{u}) ⟶ Y) :
    (C ⊗ I) ⊗ I ⟶ Y := squareParameter C ≫ U

private theorem square_top (C : SSet.{u}) {Y : SSet.{u}}
    (U : C ⊗ (Δ[2] : SSet.{u}) ⟶ Y) :
    IntervalCorrespondence.intervalFace (C ⊗ I) 1 ≫ square C U =
      C ◁ stdSimplex.δ (0 : Fin 3) ≫ U := by
  unfold square
  rw [← Category.assoc]
  apply congrArg (· ≫ U)
  apply CartesianMonoidalCategory.hom_ext
  · simp [squareParameter, IntervalCorrespondence.intervalFace]
  · simp only [squareParameter, Category.assoc, lift_snd,
      CartesianMonoidalCategory.whiskerLeft_snd]
    rw [← Category.assoc _ _ collapse]
    have h : IntervalCorrespondence.intervalFace (C ⊗ I) 1 ≫
        lift (fst (C ⊗ I) I ≫ snd C I) (snd (C ⊗ I) I) =
        snd C I ≫ IntervalCorrespondence.intervalFace I 1 := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
    rw [h, Category.assoc, collapse_top]

private theorem square_bottom (C : SSet.{u}) {Y : SSet.{u}}
    (U : C ⊗ (Δ[2] : SSet.{u}) ⟶ Y) :
    IntervalCorrespondence.intervalFace (C ⊗ I) 0 ≫ square C U =
      fst C I ≫ IntervalCorrespondence.intervalFace C 0 ≫
        C ◁ stdSimplex.δ (2 : Fin 3) ≫ U := by
  unfold square
  have hparam : IntervalCorrespondence.intervalFace (C ⊗ I) 0 ≫ squareParameter C =
      fst C I ≫ IntervalCorrespondence.intervalFace C 0 ≫ C ◁ stdSimplex.δ (2 : Fin 3) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [squareParameter, IntervalCorrespondence.intervalFace]
    · simp only [squareParameter, Category.assoc, lift_snd,
        CartesianMonoidalCategory.whiskerLeft_snd]
      rw [← Category.assoc _ _ collapse]
      have h : IntervalCorrespondence.intervalFace (C ⊗ I) 0 ≫
          lift (fst (C ⊗ I) I ≫ snd C I) (snd (C ⊗ I) I) =
          snd C I ≫ IntervalCorrespondence.intervalFace I 0 := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
      rw [h, Category.assoc, collapse_bottom, SSet.comp_const]
      simp only [IntervalCorrespondence.intervalFace,
        lift_snd_assoc, SSet.const_comp]
      rfl
  rw [← Category.assoc, hparam]
  simp only [Category.assoc]

private theorem square_side (C : SSet.{u}) {Y : SSet.{u}}
    (U : C ⊗ (Δ[2] : SSet.{u}) ⟶ Y) (i : Fin 2) :
    (IntervalCorrespondence.intervalFace C i ▷ I) ≫ square C U =
      C ◁ (vertical i ≫ collapse) ≫ U := by
  unfold square
  rw [← Category.assoc]
  apply congrArg (· ≫ U)
  apply CartesianMonoidalCategory.hom_ext
  · simp [squareParameter, IntervalCorrespondence.intervalFace]
  · simp only [squareParameter, Category.assoc, lift_snd,
      CartesianMonoidalCategory.whiskerLeft_snd]
    rw [← Category.assoc _ _ collapse]
    have h : (IntervalCorrespondence.intervalFace C i ▷ I) ≫
        lift (fst (C ⊗ I) I ≫ snd C I) (snd (C ⊗ I) I) = snd C I ≫ vertical i := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalFace, vertical, SSet.comp_const]
    rw [h, Category.assoc]

/-- Both squares use the prescribed unit at their first vertical side and
one shared mixed unit at their second vertical side. -/
theorem existsRightMateSquares {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f₀ f₁ : C ⟶ D} {g₀ g₁ : D ⟶ C}
    (α : Homotopy f₀ f₁) (η₀ : AdjunctionUnitTransformation f₀ g₀)
    (η₁ : AdjunctionUnitTransformation f₁ g₁) (hη₁ : η₁.IsUnit) :
    ∃ (β : Homotopy g₁ g₀) (γ : AdjunctionUnitTransformation f₁ g₀)
      (U V : (C ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ C),
      (IntervalCorrespondence.intervalFace C 0 ▷ I) ≫ U = η₀.h ∧
      (IntervalCorrespondence.intervalFace C 0 ▷ I) ≫ V = η₁.h ∧
      (IntervalCorrespondence.intervalFace C 1 ▷ I) ≫ U = γ.h ∧
      (IntervalCorrespondence.intervalFace C 1 ▷ I) ≫ V = γ.h ∧
      IntervalCorrespondence.intervalFace (C ⊗ I) 1 ≫ U = α.h ≫ g₀ ∧
      IntervalCorrespondence.intervalFace (C ⊗ I) 1 ≫ V = (f₁ ▷ I) ≫ β.h ∧
      IntervalCorrespondence.intervalFace (C ⊗ I) 0 ≫ U = fst C I ∧
      IntervalCorrespondence.intervalFace (C ⊗ I) 0 ≫ V = fst C I := by
  obtain ⟨β, γ, U, V, hu2, hu0, hu1, hv2, hv0, hv1⟩ :=
    existsRightMateWithPrescribedUnits α η₀ η₁ hη₁
  refine ⟨β, γ, square C U, square C V, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [square_side, collapse_left]
  · rwa [square_side, collapse_left]
  · rwa [square_side, collapse_right]
  · rwa [square_side, collapse_right]
  · rwa [square_top]
  · rwa [square_top]
  · rw [square_bottom, hu2]
    exact (congrArg (fst C I ≫ ·) η₀.h₀).trans (Category.comp_id _)
  · rw [square_bottom, hv2]
    exact (congrArg (fst C I ≫ ·) η₁.h₀).trans (Category.comp_id _)

end

end HigherToposTheory.AdjointFunctorCategories
