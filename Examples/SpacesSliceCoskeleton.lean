module

public import Examples.SpacesSliceMappingReflection
import all Examples.SpacesSliceMappingReflection
public import HigherToposTheory.Chapter6.SpacesSliceBoundaryTest

/-!
# Two moving sections of a relative coskeleton

Over the walking isomorphism the diagonal and the graph of the transposition
stay distinct in every fiber after applying the relative coskeleton unit.
In degree zero the projection itself tests the realization of the inclusion
of vertices from `SpacesSliceMappingReflection`.
-/

public section

noncomputable section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RealizationConnectivity
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

attribute [local instance] kanQuillenModelCategory coherentIso_kanComplex verticesKan

/-- The cylinder projection for the walking isomorphism. -/
abbrev cylinder := fst coherentIso.{u} coherentIso.{u}

local instance cylinder_fibration : Fibration cylinder.{u} :=
  fibration_of_trivialKanFibrations
    (trivialKanFibrations_fst_of_kanComplex_of_isWeaklyContractible
      coherentIso coherentIso coherentIso_isWeaklyContractible)

/-- Send a graph section into the relative coskeleton. -/
def graphSection (n : ℕ) (g : coherentIso.{u} ⟶ coherentIso) :=
  lift (𝟙 _) g ≫ relativeCoskUnit cylinder n

theorem graphSection_proj (n : ℕ) (g : coherentIso.{u} ⟶ coherentIso) :
    graphSection n g ≫ relativeCoskProj cylinder n = 𝟙 _ := by
  rw [graphSection, Category.assoc, relativeCoskUnit_proj, cylinder, CartesianMonoidalCategory.lift_fst]

/-- The two lifts of each vertex differ even at `n = 0`. -/
theorem graphSection_ne (n : ℕ) (v : coherentIso.{u} _⦋0⦌) :
    (graphSection n (𝟙 _)).app _ v ≠ (graphSection n swap).app _ v := by
  intro e
  have hi := ((isIso_iff_bijective _).1 (relativeCoskUnit_iso cylinder.{u} n 0 (Nat.zero_le _))).1
  have he := hi e
  have hs := congrArg ((snd coherentIso coherentIso).app (op ⦋0⦌)) he
  erw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
    CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd] at hs
  have eq := congrArg (fun x ↦ WalkingIso.equivBool (x.obj 0)) hs
  change WalkingIso.equivBool (v.obj 0) = WalkingIso.equivBool ((coherentIso.homEquivVertices _ swap) v) at eq
  rw [swap, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at eq
  exact (Bool.not_eq_self _).1 eq.symm

theorem cylinderCosk_truncated (n : ℕ) (v : (Δ[0] : SSet.{u}) ⟶ coherentIso) :
    IsHomotopyTruncated ((n : ℤ) - 1) (pullback (relativeCoskProj cylinder n) v) :=
  relativeCoskProj_truncated cylinder n v

theorem cylinderCosk_test : simplicialGeometricWeakEquivalences
    (slicePrecomp (relativeCoskProj cylinder.{u} 0) (inclusion coherentIso)
      (𝟙 _) (inclusion coherentIso) (Category.comp_id _)) :=
  relativeCoskProj_slicePrecomp_weak cylinder 0 _ (finalTruncation coherentIso)

/-- Replace the inclusion of vertices by the projection from two disjoint
copies of the walking isomorphism. -/
abbrev twoSheets := snd (vertices coherentIso.{u}) coherentIso

local instance twoSheets_fibration : Fibration twoSheets.{u} := by
  let A := vertices coherentIso.{u}
  have h : Fibration (terminal.from A) := inferInstance
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    ((SSet.modelCategoryQuillen.J.rlp).of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct A coherentIso) terminalIsTerminal)
      ((SSet.modelCategoryQuillen.fibration_iff _).1 h))

/-- The graph inclusion is a weak equivalence: projection onto the vertices
is a trivial Kan fibration. -/
theorem graphInclusion_weak :
    simplicialGeometricWeakEquivalences (lift (𝟙 _) (inclusion coherentIso.{u})) := by
  have hp := trivialKanFibrations_fst_of_kanComplex_of_isWeaklyContractible
    (vertices coherentIso.{u}) coherentIso coherentIso_isWeaklyContractible
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  apply MorphismProperty.of_postcomp _ _ _ (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hp)
  rw [CartesianMonoidalCategory.lift_fst]
  exact MorphismProperty.id_mem _ _

/-- Obtain lifts over the vertices by reflecting the actual realization test. -/
theorem twoSheets_vertex_lifts : HasLiftingProperty (boundary 0).ι twoSheets.{u} :=
  hasLiftingProperty_boundary_of_finalTruncation twoSheets 0 (inclusion coherentIso)
    _ graphInclusion_weak (CartesianMonoidalCategory.lift_snd _ _) (finalTruncation coherentIso) 0 le_rfl

/-- In positive dimensions use the moving cylinder itself as the fibration,
whose projection is a weak equivalence. -/
theorem cylinder_boundary_lifts (n : ℕ) : HasLiftingProperty (boundary n).ι cylinder.{u} := by
  have hp := trivialKanFibrations_fst_of_kanComplex_of_isWeaklyContractible
    coherentIso.{u} coherentIso coherentIso_isWeaklyContractible
  apply hasLiftingProperty_boundary_of_relativeCosk_test cylinder n _ n le_rfl
  let := relativeCoskProj_fibration cylinder.{u} n
  exact slicePrecomp_weak _ _ (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hp) _ _ _

/-- The coskeleton of the two sheets in degree zero now has contractible fibers. -/
theorem twoSheets_coskeleton_trivial : trivialKanFibrations (relativeCoskProj twoSheets.{u} 0) := by
  apply relativeCoskProj_trivial_of_boundary
  intro m hm
  rw [Nat.eq_zero_of_le_zero hm]
  exact twoSheets_vertex_lifts

/-- Recover the realization test from boundary lifts on its actual two-sheet replacement. -/
theorem twoSheets_boundary_iff (n : ℕ) :
    HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge (inclusion coherentIso.{u})) ↔
      ∀ m, m ≤ n → HasLiftingProperty (boundary m).ι twoSheets.{u} :=
  hasFinalRelativeTruncation_iff_boundary twoSheets n _ _ graphInclusion_weak
    (CartesianMonoidalCategory.lift_snd _ _)

/-- Recover the strict section test in all degrees for the cylinder from its lifts. -/
theorem cylinder_sections_of_boundary (n : ℕ) : simplicialGeometricWeakEquivalences
    (slicePrecomp (relativeCoskProj cylinder.{u} n) cylinder (𝟙 _) cylinder (Category.comp_id _)) := by
  let := relativeCoskProj_fibration cylinder.{u} n
  exact slicePrecomp_weak_of_boundary cylinder n (fun m _ ↦ cylinder_boundary_lifts m) _
    (relativeCoskProj_truncated cylinder n)

end HigherToposTheory.SpacesSliceMapping.VertexExample
