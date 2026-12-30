module

import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictCotensorFinality
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonBoundaryStrictRepresented
import all HigherToposTheory.Chapter4.FatJoinSimplices
import all HigherToposTheory.Chapter4.CoherentNerveCompositionTriangles

/-!
# Coherent restriction along the original hemispheres
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev pt := (Δ[0] : SSet.{u})
private abbrev vertex (i : Fin 3) : pt ⟶ (Δ[2] : SSet.{u}) :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)

private def arrowOrdinal : I ⊗ I ⟶ (Δ[2] : SSet.{u}) :=
  (lift (SSet.stdSimplex.isTerminalObj₀.from I) (𝟙 I) ▷ I) ≫
    fatJoinStdCylinderOrdinal 0 1

private theorem arrowOrdinal_zero :
    (SSet.ι₀ : I ⟶ I ⊗ I) ≫ arrowOrdinal =
      SSet.stdSimplex.isTerminalObj₀.from I ≫ vertex 0 := by
  apply SSet.hom_ext
  intro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.stdSimplex.ext
  intro j
  apply Fin.ext
  simp only [arrowOrdinal, NatTrans.comp_app, ConcreteCategory.comp_apply,
    fatJoinStdCylinderOrdinal_apply]
  rfl

private theorem arrowOrdinal_one :
    (SSet.ι₁ : I ⟶ I ⊗ I) ≫ arrowOrdinal = SSet.stdSimplex.δ (0 : Fin 3) := by
  apply SSet.hom_ext
  intro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.stdSimplex.ext
  intro j
  apply Fin.ext
  simp only [arrowOrdinal, NatTrans.comp_app, ConcreteCategory.comp_apply,
    fatJoinStdCylinderOrdinal_apply]
  change 1 + (z j : ℕ) = ((0 : Fin 3).succAbove (z j) : ℕ)
  generalize z j = v
  fin_cases v <;> decide

private theorem arrowOrdinal_at (i : Fin 2) :
    (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : I ⟶ I) (𝟙 I)) ≫
      arrowOrdinal = SSet.stdSimplex.δ (if i = 0 then (2 : Fin 3) else 1) := by
  apply SSet.hom_ext
  intro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.stdSimplex.ext
  intro j
  apply Fin.ext
  simp only [arrowOrdinal, NatTrans.comp_app, ConcreteCategory.comp_apply,
    fatJoinStdCylinderOrdinal_apply]
  change (if z j = 0 then 0 else 0 + 1 + (i : ℕ)) =
    ((if i = 0 then (2 : Fin 3) else 1).succAbove (z j) : ℕ)
  generalize z j = v
  fin_cases i <;> fin_cases v <;> decide

variable {H D T K : SSet.{u}}

/-- A single prism for the supplied arrow. The initial vertex and last edge
are prescribed before the probe or the indexing shape is chosen. -/
structure ArrowExtensionPrism (a : D _⦋0⦌) (e : I ⟶ D) where
  prism : H ⊗ (Δ[2] : SSet.{u}) ⟶ D
  first : lift (𝟙 H) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3))) ≫
    prism = SSet.const a
  last : (H ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ prism = snd H I ≫ e

private def arrowPrismCoordinates (l : T ⊗ K ⟶ H) :
    (T ⊗ (K ⊗ I)) ⊗ I ⟶ H ⊗ (Δ[2] : SSet.{u}) :=
  lift
    (fst _ _ ≫ lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ l)
    (lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _) ≫ arrowOrdinal)

private theorem arrowPrismCoordinates_zero (l : T ⊗ K ⟶ H) :
    SSet.ι₀ ≫ arrowPrismCoordinates l =
      lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ l ≫
        lift (𝟙 H) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3))) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [arrowPrismCoordinates]
  · have h : (SSet.ι₀ : T ⊗ (K ⊗ I) ⟶ (T ⊗ (K ⊗ I)) ⊗ I) ≫
        lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _) =
      (snd T (K ⊗ I) ≫ snd K I) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀_snd, SSet.comp_const]
    simp only [arrowPrismCoordinates, Category.assoc, CartesianMonoidalCategory.lift_snd]
    rw [← Category.assoc SSet.ι₀, h, Category.assoc, arrowOrdinal_zero, Category.assoc]
    simp only [vertex, SSet.comp_const]

private theorem arrowPrismCoordinates_one (l : T ⊗ K ⟶ H) :
    SSet.ι₁ ≫ arrowPrismCoordinates l =
      lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ l) (snd _ _ ≫ snd _ _) ≫
        (H ◁ SSet.stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [arrowPrismCoordinates]
  · have h : (SSet.ι₁ : T ⊗ (K ⊗ I) ⟶ (T ⊗ (K ⊗ I)) ⊗ I) ≫
        lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _) =
      (snd T (K ⊗ I) ≫ snd K I) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁_snd, SSet.comp_const]
    simp only [arrowPrismCoordinates, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc]
    rw [← Category.assoc SSet.ι₁, h, Category.assoc, arrowOrdinal_one]
    exact Category.assoc _ _ _

/-- The triangle prism presents the full extension of the prescribed
arrow on the indexing shape, with the original probe as its apex. -/
def ArrowExtensionPrism.extension {a : D _⦋0⦌} {e : I ⟶ D}
    (P : ArrowExtensionPrism (H := H) a e) (l : T ⊗ K ⟶ H) :
    fatJoin T (K ⊗ I) ⟶ D :=
  fatJoin.desc (SSet.const a) (arrowPrismCoordinates l ≫ P.prism) (snd K I ≫ e)
    (by rw [← Category.assoc, arrowPrismCoordinates_zero, Category.assoc,
      Category.assoc, P.first, SSet.comp_const, SSet.comp_const, SSet.comp_const])
    (by rw [← Category.assoc, arrowPrismCoordinates_one, Category.assoc, P.last]
        simp)

@[reassoc]
theorem ArrowExtensionPrism.extension_base {a : D _⦋0⦌} {e : I ⟶ D}
    (P : ArrowExtensionPrism (H := H) a e) (l : T ⊗ K ⟶ H) :
    fatJoinInr T (K ⊗ I) ≫ P.extension l = snd K I ≫ e :=
  fatJoin.inr_desc _ _ _ _ _

/-- Reindex the coherent prism on the actual shape map, including all
simplices of the lower lift. -/
theorem ArrowExtensionPrism.extension_restrict {A : SSet.{u}} {a : D _⦋0⦌} {e : I ⟶ D}
    (P : ArrowExtensionPrism (H := H) a e) (l : T ⊗ K ⟶ H) (j : A ⟶ K) :
    fatJoin.map (𝟙 T) (j ▷ I) ≫ P.extension l = P.extension ((T ◁ j) ≫ l) := by
  apply fatJoin.hom_ext
  · simp [ArrowExtensionPrism.extension]
  · rw [← Category.assoc, fatJoin.cylinder_map, Category.assoc]
    simp only [ArrowExtensionPrism.extension, fatJoin.cylinder_desc, ← Category.assoc]
    apply congrArg (· ≫ P.prism)
    apply CartesianMonoidalCategory.hom_ext
    · simp only [arrowPrismCoordinates, Category.assoc, CartesianMonoidalCategory.lift_fst]
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc]
      simp only [← Category.assoc _ _ l]
      apply congrArg (· ≫ l)
      apply congrArg (fst (T ⊗ (A ⊗ I)) I ≫ ·)
      apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp only [arrowPrismCoordinates, Category.assoc, CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc _ _ arrowOrdinal]
      apply congrArg (· ≫ arrowOrdinal)
      apply CartesianMonoidalCategory.hom_ext <;> simp [tensorHom_def]
  · simp [ArrowExtensionPrism.extension]

private abbrev shapeEndpoint (K : SSet.{u}) (i : Fin 2) : K ⟶ K ⊗ I :=
  lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))

/-- A face at a specified endpoint of the supplied arrow is read from the
same composition prism. This retains the entire probe parameter. -/
theorem ArrowExtensionPrism.extension_face {a : D _⦋0⦌} {e : I ⟶ D}
    (P : ArrowExtensionPrism (H := H) a e) (l : T ⊗ K ⟶ H) (i : Fin 2) :
    fatJoinCylinder T K ≫ fatJoin.map (𝟙 T) (shapeEndpoint K i) ≫ P.extension l =
      (l ▷ I) ≫ (H ◁ SSet.stdSimplex.δ (if i = 0 then (2 : Fin 3) else 1)) ≫ P.prism := by
  rw [← Category.assoc, fatJoin.cylinder_map, Category.assoc]
  simp only [ArrowExtensionPrism.extension, fatJoin.cylinder_desc, ← Category.assoc]
  apply congrArg (· ≫ P.prism)
  apply CartesianMonoidalCategory.hom_ext
  · simp only [arrowPrismCoordinates, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerRight_fst_assoc,
      CartesianMonoidalCategory.whiskerLeft_fst]
    rw [CartesianMonoidalCategory.whiskerRight_fst]
    simp only [← Category.assoc _ _ l]
    apply congrArg (· ≫ l)
    have h : (𝟙 T ⊗ₘ shapeEndpoint K i) ≫
        lift (fst T (K ⊗ I)) (snd T (K ⊗ I) ≫ fst K I) = 𝟙 (T ⊗ K) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    exact (congrArg (fst (T ⊗ K) I ≫ ·) h).trans (Category.comp_id _)
  · have h : (((𝟙 T ⊗ₘ shapeEndpoint K i) ▷ I) ≫
        lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _)) =
        snd (T ⊗ K) I ≫ lift
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : I ⟶ I) (𝟙 I) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [tensorHom_def, SSet.comp_const]
    simp only [arrowPrismCoordinates, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerLeft_snd]
    rw [reassoc_of% h, arrowOrdinal_at, CartesianMonoidalCategory.whiskerRight_snd_assoc]

end

end HigherToposTheory.RelativeHomotopyBoundary
