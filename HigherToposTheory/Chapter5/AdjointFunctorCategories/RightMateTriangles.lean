module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.StrictUnit
import HigherToposTheory.Chapter5.AdjointFunctorCategories.ParametricOuterTriangle
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.RelativeMateGate
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.MateTriangles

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

theorem leftMateTriangle {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f₀ f₁ : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f₀ g) (hη : η.IsUnit)
    (γ : AdjunctionUnitTransformation f₁ g) : LeftMateTriangle η γ := by
  let M := correspondence g
  let : InnerFibration M.projection := (isCartesianFibration_correspondence g).innerFibration
  obtain ⟨E, hE, hEc⟩ := exists_strict_unitCylinder η
  obtain ⟨B, hB, _⟩ := exists_strict_unitCylinder γ
  let t := snd C J ≫ stdSimplex.σ (1 : Fin 2)
  have hstart : C ◁ stdSimplex.δ (1 : Fin 2) ≫ E.hom =
      C ◁ stdSimplex.δ (1 : Fin 2) ≫ B.hom := by
    rw [whisker_δ, Category.assoc, Category.assoc]
    change fst C Δ[0] ≫ intervalFace C 0 ≫ E.hom = fst C Δ[0] ≫ intervalFace C 0 ≫ B.hom
    rw [E.atSource, B.atSource]
  obtain ⟨U, hUOver, hU₂, hU₁⟩ := fillParametricFirstOuterTriangle
    (M.isCocartesianFibration_of_associatedLeft ⟨E, hEc hη⟩) E.hom B.hom t (hEc hη) hstart
    (by dsimp only [t]; rw [E.over, whiskerLeft_snd_assoc,
      show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 I from
        CosimplicialObject.δ_comp_σ_succ (i := (1 : Fin 2)) stdSimplex, Category.comp_id])
    (by dsimp only [t]; rw [B.over, whiskerLeft_snd_assoc,
      show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 I from
        CosimplicialObject.δ_comp_σ_self (i := (1 : Fin 2)) stdSimplex, Category.comp_id])
  let a := C ◁ stdSimplex.δ (0 : Fin 3) ≫ U
  have ha : a ≫ M.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    dsimp only [a]
    rw [Category.assoc, hUOver]
    dsimp only [t]
    rw [whiskerLeft_snd_assoc]
    have hs : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : I ⟶ I) := by
      apply SSet.yonedaEquiv.injective
      apply (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective
      apply SimplexCategory.Hom.ext
      ext i
      fin_cases i <;> rfl
    rw [hs, SSet.comp_const]
  let aFiber : C ⊗ I ⟶ correspondenceFiber M.projection 1 :=
    pullback.lift a (stdSimplex.isTerminalObj₀.from _) (by rw [ha, SSet.comp_const])
  let aD := aFiber ≫ (targetFiberIso g).inv
  have haD : aD ≫ M.targetInclusion = a := by
    change (aFiber ≫ (targetFiberIso g).inv) ≫ (targetFiberIso g).hom ≫ pullback.fst _ _ = a
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact pullback.lift_fst _ _ _
  have hEnd (i : Fin 2) : intervalFace C i ≫ aD = (if i = 0 then f₀ else f₁) := by
    let : Mono M.targetInclusion := by
      change Mono ((targetFiberIso g).hom ≫ pullback.fst M.projection
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ I))
      let : Mono (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ I) :=
        stdSimplex.isTerminalObj₀.mono_from _
      infer_instance
    apply (cancel_mono M.targetInclusion).1
    rw [Category.assoc, haD]
    fin_cases i
    · change intervalFace C 0 ≫ (C ◁ stdSimplex.δ (0 : Fin 3) ≫ U) = f₀ ≫ M.targetInclusion
      rw [← Category.assoc]
      have hf : intervalFace C 0 ≫ C ◁ stdSimplex.δ (0 : Fin 3) =
          intervalFace C 1 ≫ C ◁ stdSimplex.δ (2 : Fin 3) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [intervalFace]
        · simp only [Category.assoc, whiskerLeft_snd, intervalFace, lift_snd_assoc, SSet.const_comp]
          rfl
      rw [hf, Category.assoc, hU₂, E.atTarget]
    · change intervalFace C 1 ≫ (C ◁ stdSimplex.δ (0 : Fin 3) ≫ U) = f₁ ≫ M.targetInclusion
      rw [← Category.assoc, ← longFace₁, Category.assoc, hU₁, B.atTarget]
  let α : Homotopy f₀ f₁ :=
    { h := aD
      h₀ := hEnd 0
      h₁ := hEnd 1
      rel := ((Subcomplex.isInitialBot (X := C)).isInitialObj (tensorRight I)).hom_ext _ _ }
  refine ⟨α, U ≫ sourceCoordinate g, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hU₂, hE]
  · rw [← Category.assoc]
    change a ≫ sourceCoordinate g = aD ≫ g
    rw [← haD, Category.assoc, targetInclusion_sourceCoordinate]
  · rw [← Category.assoc, hU₁, hB]

public theorem rightEdgeTriangles {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f₀ f₁ : C ⟶ D} {g₀ g₁ : D ⟶ C}
    (β : Homotopy g₁ g₀) (η₀ : AdjunctionUnitTransformation f₀ g₀)
    (η₁ : AdjunctionUnitTransformation f₁ g₁) (hη₀ : η₀.IsUnit) :
    ∃ (α : Homotopy f₀ f₁) (γ : AdjunctionUnitTransformation f₁ g₀)
      (U V : C ⊗ (Δ[2] : SSet.{u}) ⟶ C),
      C ◁ stdSimplex.δ (2 : Fin 3) ≫ U = η₀.h ∧
      C ◁ stdSimplex.δ (0 : Fin 3) ≫ U = α.h ≫ g₀ ∧
      C ◁ stdSimplex.δ (1 : Fin 3) ≫ U = γ.h ∧
      C ◁ stdSimplex.δ (2 : Fin 3) ≫ V = η₁.h ∧
      C ◁ stdSimplex.δ (0 : Fin 3) ≫ V = (f₁ ▷ (Δ[1] : SSet.{u})) ≫ β.h ∧
      C ◁ stdSimplex.δ (1 : Fin 3) ≫ V = γ.h :=
  rightEdgeTriangles_of_leftMateTriangle β η₀ η₁ (leftMateTriangle η₀ hη₀)

end

end HigherToposTheory.AdjointFunctorCategories
