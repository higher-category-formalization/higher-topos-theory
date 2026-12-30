module

import HigherToposTheory.Chapter4.WeakExponentialLimit.OneSkeletonSymmetricUnit
import all Examples.WeakExponentialExponentMate
import all Examples.WeakExponentialCofinalUnit

/-!
# One-skeleton extension on the four-element chain

No global readback is supplied. The image of `0 ⟶ 3` has distinct endpoints.
For this particular target we can also identify the extending left adjoint:
maps into the opposite of a poset nerve are determined by their vertices.
-/

open CategoryTheory MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace WeakExponentialExponentMateExamples

noncomputable section

private abbrev j := (C.skeleton 2).ι

private theorem left_eq {G : C ⟶ C.op} (hj : j ≫ G = j ≫ L) : G = L := by
  have eq : opFunctor.map G ≫ opFunctorCompOpFunctorIso.hom.app C =
      opFunctor.map L ≫ opFunctorCompOpFunctorIso.hom.app C := by
    apply ext_from_vertices (V := C.op)
    intro a
    let v : (C.skeleton 2 : SSet.{0}) _⦋0⦌ := ⟨opObjEquiv a, C.mem_skeleton _⟩
    exact congrArg (fun f ↦ opObjEquiv (f.app (op ⦋0⦌) v)) hj
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro y
  apply opObjEquiv.injective
  exact congrArg (fun f : C.op ⟶ C ↦ f.app d (opObjEquiv.symm y)) eq

local instance : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op

/-- Specialize the relative theorem directly to the pointwise end. The
one-skeleton equality fixes the entire moving edge, not just its vertices. -/
private theorem movingEdgeExtension :
    ∃ (t : Δ[0] ⟶ comparisonEnd (𝟙 C) (L ≫ R)) (G : C ⟶ C.op)
      (η : AdjunctionUnitTransformation G R),
      η.IsUnit ∧ (rise.map G).edge = (rise.map L).edge ∧
      G.app (op ⦋0⦌) (point 0) ≠ G.app (op ⦋0⦌) (point 3) ∧
      ∀ a, (η.component a).edge = MappingEnd.edgeAt t (Edge.id a).edge := by
  obtain ⟨t, ht⟩ := chosen.exists_symmetricUnitEnd_pointwise (point 1) interchange
  obtain ⟨G, η, _, hu, hj, he, _⟩ := exists_oneSkeleton_unit L R t ht
  obtain ⟨_, _, _, _, _, _, _, hL, _⟩ := movingEndUnits
  refine ⟨t, G, η, hu, ?_, ?_, he⟩
  · let v : (C.skeleton 2 : SSet.{0}) _⦋1⦌ := ⟨rise.edge, C.mem_skeleton _⟩
    exact congrArg (fun f ↦ f.app (op ⦋1⦌) v) hj
  · rwa [left_eq hj]

/-- Here the extending unit itself is a unit for `L`, retaining the
interchange triangles at both ends of `0 ⟶ 3`. -/
private theorem movingOneSkeletonUnit :
    IsQuasicategoryLeftAdjoint L R ∧
    ∃ η : AdjunctionUnitTransformation L R, η.IsUnit ∧
      (η.component (point 0)).edge ≠ (Edge.id (point 0)).edge ∧
      (η.component (point 0)).edge ≠ (η.component (point 3)).edge ∧
      chosen.SymmetricUnitTriangles (point 1) interchange (point 0) (η.component (point 0)).edge ∧
      chosen.SymmetricUnitTriangles (point 1) interchange (point 3) (η.component (point 3)).edge ∧
      ∃ (s : twistedArrow C ⟶ twistedArrow C), ∃ H,
        IsCutNormalization (Functor.whiskerLeft twistedArrowOrdinal.op j ≫ s) H ∧
        twistedCylinder (j ▷ Δ[1] ≫ η.h) = ι₀ ≫ H := by
  obtain ⟨G, η, ha, hu, hj, ht, _, s, _, _, _, _, H, h, he, _⟩ :=
    chosen.exists_oneSkeleton_symmetricUnit (point 1) interchange
  have hG := left_eq hj
  subst G
  refine ⟨ha, η, hu, unitAtZero_moves _, ?_, ht _, ht _, s, H, h, he⟩
  intro e
  have eq := (η.component (point 0)).src_eq
  rw [e, (η.component (point 3)).src_eq] at eq
  exact (by decide : (3 : A) ≠ 0) (nerveEquiv.symm.injective eq)

end

end WeakExponentialExponentMateExamples
