import HigherToposTheory.Chapter4.PointedYonedaTriangles

/-! In the standard 2-simplex, lifting the second edge with the first vertex
fixed starts at the first edge and ends at the nondegenerate long edge. -/

open CategoryTheory CartesianMonoidalCategory HigherToposTheory MonoidalCategory Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

noncomputable section

private def edgeFamily {S : SSet.{0}} (e : (Δ[1] : SSet.{0}) ⟶ S) :
    (Δ[0] : SSet.{0}) ⟶ cylinderMappingFiber
      (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
      (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) :=
  (cylinderMappingFiberHomEquiv _ _).symm ⟨fst _ _ ≫ e, by
    constructor
    · rw [← Category.assoc, show leftCylinderEndpoint 0 (Δ[0] : SSet.{0}) ≫ fst Δ[1] Δ[0] =
          SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) from lift_fst _ _,
        SSet.const_comp]
    · rw [← Category.assoc, show leftCylinderEndpoint 1 (Δ[0] : SSet.{0}) ≫ fst Δ[1] Δ[0] =
          SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) from lift_fst _ _,
        SSet.const_comp]⟩

private theorem edgeFamily_prism {S : SSet.{0}} (e : (Δ[1] : SSet.{0}) ⟶ S) :
    cylinderFamilyPrism (edgeFamily e) = snd _ _ ≫ e := by
  rw [cylinderFamilyPrism, edgeFamily, Equiv.apply_symm_apply]
  rfl

private def first := edgeFamily (SSet.stdSimplex.δ (2 : Fin 3))
private def second := edgeFamily (SSet.stdSimplex.δ (0 : Fin 3))
private def long := edgeFamily (SSet.stdSimplex.δ (1 : Fin 3))

private def standardTriangle : CylinderFamilyTriangle first second long where
  triangle := snd _ _
  edge₀₁ := by
    rw [whiskerLeft_snd]
    exact (edgeFamily_prism (SSet.stdSimplex.δ (2 : Fin 3))).symm
  edge₁₂ := by
    rw [whiskerLeft_snd]
    exact (edgeFamily_prism (SSet.stdSimplex.δ (0 : Fin 3))).symm
  edge₀₂ := by
    rw [whiskerLeft_snd]
    exact (edgeFamily_prism (SSet.stdSimplex.δ (1 : Fin 3))).symm

example :
    SSet.ι₀ ≫ standardTriangle.fixedSourceLift =
        first ≫ cylinderToFixedSource (SSet.stdSimplex.obj₀Equiv.symm 0)
          (SSet.stdSimplex.obj₀Equiv.symm 1) ∧
      SSet.ι₁ ≫ standardTriangle.fixedSourceLift =
        long ≫ cylinderToFixedSource (SSet.stdSimplex.obj₀Equiv.symm 0)
          (SSet.stdSimplex.obj₀Equiv.symm 2) :=
  ⟨standardTriangle.fixedSourceLift_zero, standardTriangle.fixedSourceLift_one⟩
