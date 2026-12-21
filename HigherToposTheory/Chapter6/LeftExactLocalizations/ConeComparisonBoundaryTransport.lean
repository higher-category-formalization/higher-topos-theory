module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.ComparisonBoundaryTransport
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.InternalHomPushout

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint quasicategoryIsofibrations_pre_of_mono)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]

private theorem reassociate_cylinderEnd (K : SSet.{u}) (k : Fin 2) :
    (K ◁ (lift (𝟙 (I : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm k)))) ≫
      (α_ K I I).inv =
      lift (𝟙 (K ⊗ I)) (SSet.const (stdSimplex.obj₀Equiv.symm k)) := by
  rfl

private theorem reassociate_leftCylinderEnd (K : SSet.{u}) (k : Fin 2) :
    (K ◁ leftCylinderEndpoint k I) ≫ (α_ K I I).inv =
      (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ▷ I) := by
  rfl

/-- Correct the base of the supplied comparison along a homotopy relative
to both endpoints. The original endpoint diagrams and inversion of the
original evaluated apex determine the output comparison. -/
theorem exists_inverted_coneComparison_over_baseHomotopy {K A X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory]
    (i : K ⟶ A) [Mono i] (L : X ⟶ Y) (a : A _⦋0⦌)
    (F : A ⊗ (I : SSet.{u}) ⟶ X)
    (H : (K ⊗ (I : SSet.{u})) ⊗ I ⟶ X)
    (S : K ⊗ (I : SSet.{u}) ⟶ X)
    (h₀ : SSet.ι₀ ≫ H = S)
    (h₁ : SSet.ι₁ ≫ H = (i ▷ I) ≫ F)
    (hEnd₀ : (SSet.ι₀ ▷ I) ≫ H = fst K I ≫ SSet.ι₀ ≫ S)
    (hEnd₁ : (SSet.ι₁ ▷ I) ≫ H = fst K I ≫ SSet.ι₁ ≫ S)
    (hInv : curry F ≫ evalAtVertex a X ∈ invertedArrows L) :
    ∃ G : (I : SSet.{u}) ⟶ (ihom A).obj X,
      G ≫ (pre i).app X = curry S ∧
      stdSimplex.δ (1 : Fin 2) ≫ G = stdSimplex.δ (1 : Fin 2) ≫ curry F ∧
      stdSimplex.δ (0 : Fin 2) ≫ G = stdSimplex.δ (0 : Fin 2) ≫ curry F ∧
      G ≫ evalAtVertex a X ∈ invertedArrows L := by
  let p := (pre i).app X
  let : InnerFibration p := ((SSet.quasicategoryIsofibrations_iff _).1
    (quasicategoryIsofibrations_pre_of_mono i X)).1
  let : ((ihom K).obj X).Quasicategory := quasicategory_ihom _ _
  let W := curry ((α_ K I I).inv ≫ H)
  have hAt (k : Fin 2) : lift (𝟙 (I : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ W =
      curry (lift (𝟙 (K ⊗ I)) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ H) := by
    dsimp only [W]
    rw [← curry_natural_left, ← Category.assoc, reassociate_cylinderEnd]
  have hW₀ : SSet.ι₀ ≫ W = curry S := (hAt 0).trans (congrArg curry h₀)
  have hW₁ : SSet.ι₁ ≫ W = curry F ≫ p :=
    (hAt 1).trans ((congrArg curry h₁).trans (curry_pre_app i F))
  have hSync₀ : SSet.ι₀ ≫ (i ▷ I) ≫ F = SSet.ι₀ ≫ S := by
    rw [← h₁, ← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hEnd₀, SSet.ι₁_fst_assoc]
  have hSync₁ : SSet.ι₁ ≫ (i ▷ I) ≫ F = SSet.ι₁ ≫ S := by
    rw [← h₁, ← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hEnd₁, SSet.ι₁_fst_assoc]
  rw [← hSync₀] at hEnd₀
  rw [← hSync₁] at hEnd₁
  have hSide (k : Fin 2) (h :
      (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ▷ I) ≫ H =
        fst K I ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ (i ▷ I) ≫ F) :
      leftCylinderEndpoint k I ≫ W =
        SSet.const (SSet.yonedaEquiv (stdSimplex.δ k.rev ≫ curry F)) ≫ p := by
    apply uncurry_injective
    dsimp only [W, p]
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, reassociate_leftCylinderEnd, h,
      uncurry_pre_app]
    have hk : stdSimplex.δ k.rev = SSet.const (stdSimplex.obj₀Equiv.symm k) := by
      fin_cases k
      · exact stdSimplex.δ_one_eq_const
      · exact stdSimplex.δ_zero_eq_const
    have hChosen : SSet.const (SSet.yonedaEquiv (stdSimplex.δ k.rev ≫ curry F)) =
        (SSet.const (stdSimplex.obj₀Equiv.symm k) : (I : SSet.{u}) ⟶ I) ≫ curry F := by
      rw [hk, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.const_comp]
    rw [hChosen, uncurry_natural_left, uncurry_curry]
    simp only [← Category.assoc]
    congr 1
  obtain ⟨G, hG, hG₀, hG₁, hi⟩ :=
    exists_inverted_edge_over_parallelHomotopy p (evalAtVertex a X) L (curry F) W
      hW₁ (hSide 0 hEnd₀) (hSide 1 hEnd₁) hInv
  exact ⟨G, hG.trans hW₀, hG₀, hG₁, hi⟩

end HigherToposTheory
