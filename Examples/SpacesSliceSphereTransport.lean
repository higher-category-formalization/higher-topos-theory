module

public import Examples.SpacesSliceRestrictionTest
import all Examples.SpacesSliceMappingReflection
public import HigherToposTheory.Chapter6.SpacesSliceSphereTransport

/-!
# A moving realization and its graph replacement

The involution of the walking isomorphism acts on its discrete rows. Its
realization is represented by the involution itself. Replace it by the graph
of its inverse followed by the cylinder projection, so transport changes both
the domain and the actual map to the base.
-/

public section

noncomputable section

open CategoryTheory HomotopicalAlgebra MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open LeanFormalizations.Quasicategories HigherToposTheory.BisimplicialDiagonal
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

attribute [local instance] kanQuillenModelCategory coherentIso_kanComplex cylinderKan

private theorem swap_label (v : coherentIso.{u} _⦋0⦌) :
    WalkingIso.equivBool ((swap.app _ v).obj 0) = !WalkingIso.equivBool (v.obj 0) := by
  change WalkingIso.equivBool (coherentIso.homEquivVertices _ swap v) = _
  rw [swap, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem swap_involutive : swap.{u} ≫ swap = 𝟙 _ := by
  apply (coherentIso.homEquivVertices _).injective
  funext v
  apply WalkingIso.equivBool.injective
  change WalkingIso.equivBool ((swap.app _ (swap.app _ v)).obj 0) = WalkingIso.equivBool (v.obj 0)
  rw [swap_label, swap_label, Bool.not_not]

theorem swap_moves (v : coherentIso.{u} _⦋0⦌) : swap.app _ v ≠ v := by
  intro h
  have e := swap_label v
  rw [h] at e
  exact (Bool.not_eq_self _).1 e.symm

abbrev swapRows : rows coherentIso.{u} ⟶ rows coherentIso.{u} :=
  Functor.whiskerRight swap (Functor.const SimplexCategoryᵒᵖ)

theorem swapRows_weak (d : ℕ) :
    simplicialGeometricWeakEquivalences (swapRows.{u}.app (op ⦋d⦌)) := by
  let : IsIso swap.{u} := ⟨swap, swap_involutive, swap_involutive⟩
  exact simplicialGeometricWeakEquivalences.of_isIso
    ((Functor.const SimplexCategoryᵒᵖ).map (swap.{u}.app (op ⦋d⦌)))

/-- The realization square supplies the hypothesis of the transport test in every degree. -/
theorem swap_final (n : ℕ) :
    HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge swap.{u}) :=
  hasFinalRelativeTruncation_spacesEdge_of_replacement (X := coherentIso) (Y := coherentIso)
    swapRows n (fun d _ ↦ swapRows_weak d)
    (realizationIso (rows coherentIso)).hom (realizationIso (rows coherentIso)).hom swap
    (simplicialGeometricWeakEquivalences.of_isIso (realizationIso (rows coherentIso)).hom)
    (simplicialGeometricWeakEquivalences.of_isIso (realizationIso (rows coherentIso)).hom)
    (realizationIso_natural swapRows).symm

abbrev swapGraph : coherentIso.{u} ⟶ coherentIso ⊗ coherentIso := lift swap (𝟙 _)

local instance swapGraph_mono : Mono swapGraph.{u} where
  right_cancellation f g h := by
    simpa only [swapGraph, Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
      using congrArg (· ≫ snd _ _) h

theorem swapGraph_weak : simplicialGeometricWeakEquivalences swapGraph.{u} := by
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let : IsIso swap.{u} := ⟨swap, swap_involutive, swap_involutive⟩
  have hp := trivialKanFibrations_fst_of_kanComplex_of_isWeaklyContractible
    coherentIso.{u} coherentIso coherentIso_isWeaklyContractible
  apply MorphismProperty.of_postcomp _ _ _ (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hp)
  rw [swapGraph, CartesianMonoidalCategory.lift_fst]
  exact simplicialGeometricWeakEquivalences.of_isIso _

/-- Compare the two actual vertices of the original slice, not just their fibers. -/
theorem swap_transport (k : ℕ) :
    HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge swap.{u})) k ↔
      HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge cylinder.{u})) k :=
  hasTrivialHomotopyGroup_spacesEdge_iff_of_replacement swap swapGraph cylinder
    swapGraph_weak (CartesianMonoidalCategory.lift_fst _ _) k

end HigherToposTheory.SpacesSliceMapping.VertexExample
