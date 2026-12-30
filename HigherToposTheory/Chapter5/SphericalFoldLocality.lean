module

public import HigherToposTheory.Chapter5.TruncationFoldFamily
public import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter5.TruncatedDiagonal
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

/-! Locality for the original spherical folds, using the boundary-diagonal criterion
of HTT Lemma 5.5.6.17. -/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.TruncationReflection

noncomputable section

private theorem fold_isIso_nativePrecomposition_iff_truncated {C : SSet.{u}} [C.Quasicategory]
    {k : ℤ} (hk : -2 ≤ k) {x : C _⦋0⦌}
    (F : ConstantColimitFold (∂Δ[(k + 2).toNat] : SSet.{u}) C x) (z : C _⦋0⦌) :
    IsIso (LocalEquivalences.nativePrecomposition z F.edge) ↔
      IsHomotopyTruncated k (HigherToposTheory.rightMappingSpace x z) := by
  let X := LeanFormalizations.Quasicategories.rightMappingSpace x z
  let : X.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x z
  have hq := ConstantColimitFold.nativePrecomposition_iff_diagonal F z
  change IsIso (LocalEquivalences.nativePrecomposition z F.edge) ↔
    IsIso (toKanHomotopyCategory.map (curry (snd (∂Δ[(k + 2).toNat] : SSet.{u}) X))) at hq
  rw [hq]
  have he : curry (snd (∂Δ[(k + 2).toNat] : SSet.{u}) X) =
      functorDiagonal (∂Δ[(k + 2).toNat] : SSet.{u}) X := by
    apply uncurry_injective
    rw [uncurry_curry, uncurry_functorDiagonal]
  rw [he]
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).trans
    ((isHomotopyTruncated_iff_functorDiagonal hk).symm.trans
      (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x z).hom) k).symm)

/-- Locality for precisely the original coherent spherical fold family detects the
Book's truncated objects. -/
theorem isLocal_sphericalFolds_iff_truncated {C : SSet.{u}} [C.Quasicategory]
    {k : ℤ} (hk : -2 ≤ k)
    (F : ConstantColimitFold (∂Δ[(k + 2).toNat] : SSet.{u}) (functorSimplicialSet C C)
      ((functorSimplicialSetVertexEquiv C C).symm (𝟙 C)))
    (h : ∀ x : C _⦋0⦌, ∃ q : simplicialRightCone (∂Δ[(k + 2).toNat] : SSet.{u}) ⟶ C,
      simplicialRightConeDiagram.app (∂Δ[(k + 2).toNat] : SSet.{u}) ≫ q = SSet.const x ∧ IsColimitDiagram q)
    (z : C _⦋0⦌) :
    LocalEquivalences.IsLocal
      (Set.range fun x : C _⦋0⦌ ↦ edgeOfArrowVertex (F.arrowFamily.app (op ⦋0⦌) x)) z ↔
      IsTruncatedObject k z := by
  rw [LocalEquivalences.isLocal_iff_nativePrecomposition, IsTruncatedObject]
  constructor
  · intro hl x
    apply (fold_isIso_nativePrecomposition_iff_truncated hk (F.evaluate h x) z).1
    rw [← F.arrowFamily_app h x]
    exact hl _ ⟨x, rfl⟩
  · intro ht f hf
    obtain ⟨x, rfl⟩ := hf
    change IsIso (LocalEquivalences.nativePrecomposition z
      (edgeOfArrowVertex (F.arrowFamily.app (op ⦋0⦌) x)))
    rw [F.arrowFamily_app h x]
    exact (fold_isIso_nativePrecomposition_iff_truncated hk (F.evaluate h x) z).2 (ht x)

end

end HigherToposTheory.TruncationReflection
