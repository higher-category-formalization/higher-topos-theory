module

import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-! Reuse the precise mapping-space comparison of the strict enriched
slice. This is the comparison applied to the opposite of the Kan
enrichment for a pointed sphere. -/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000

variable {C : SmallSimplicialCategory.{u}} (z : C)
  [∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex]
  [∀ x y : strictEnrichedSlice z, (x ⟶[SSet.{u}] y).KanComplex]
  (a b : strictEnrichedSlice z)
  [Fibration (enrichedHomPostcompose a.left (strictSlicePoint z b))]

/-- On the two actual slice vertices the existing comparison induces
a geometric equivalence of right mapping spaces. -/
theorem strictPointedSphereMappingComparison_geometric :
    simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (strictComparison z)
        (strictVertex z a) (strictVertex z b)) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let i := (rightMappingSpaceIso (strictVertex z a) (strictVertex z b)).hom
  let f := LeanFormalizations.Quasicategories.rightMappingSpaceMap (strictComparison z)
    (strictVertex z a) (strictVertex z b)
  let j := (sliceMappingPullbackIso (EnrichedOver.nervePoint (ForgetEnrichment.of SSet.{u} z))
    (comparedVertex z a) (comparedVertex z b)).hom
  have hi : W i := W.of_isIso i
  have hj : W j := W.of_isIso j
  have hh : W (coherentHomToRightMapping a b) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse (coherentHom_homotopyInverse a b)
  have hf : W (coherentHomToRightMapping a b ≫ i ≫ f ≫ j) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse (strictComparison_mapping z a b)
  exact (W.postcomp_iff f j hj).1 ((W.precomp_iff i _ hi).1 ((W.precomp_iff _ _ hh).1 hf))

/-- In the exact strict slice, the existing mapping-space criterion
gives ordinary full faithfulness when each enriched postcomposition
map in the slice is a fibration. -/
theorem strictPointedSphereMappingComparison_ordinary
    [hFib : ∀ x y : strictEnrichedSlice z,
      Fibration (enrichedHomPostcompose x.left (strictSlicePoint z y))] :
    Nonempty (mapHomotopyCategory (strictComparison z)).FullyFaithful := by
  let : (simplicialNerveFunctor.obj C).Quasicategory :=
    SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} C)
  let : (simplicialNerveFunctor.obj (strictEnrichedSlice z)).Quasicategory :=
    SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} (strictEnrichedSlice z))
  let : (leftJoinExtensions (EnrichedOver.nervePoint (ForgetEnrichment.of SSet.{u} z))).Quasicategory :=
    quasicategory_leftJoinExtensions _
  apply SimplicialMap.IsFullyFaithful.ordinary
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
  intro x y
  obtain ⟨x, rfl⟩ := (coherentNerveVertexEquiv (strictEnrichedSlice z)).symm.surjective x
  obtain ⟨y, rfl⟩ := (coherentNerveVertexEquiv (strictEnrichedSlice z)).symm.surjective y
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let a := strictVertex z x
  let b := strictVertex z y
  let a' := comparedVertex z x
  let b' := comparedVertex z y
  let f := HigherToposTheory.rightMappingSpaceMap (strictComparison z) a b
  let g := LeanFormalizations.Quasicategories.rightMappingSpaceMap (strictComparison z) a b
  let i := (rightMappingSpaceIso a b).hom
  let j := (rightMappingSpaceIso a' b').hom
  have hg : W g := strictPointedSphereMappingComparison_geometric z x y
  have hn : f ≫ j = i ≫ g := rightMappingSpaceIso_naturality (strictComparison z) a b
  have hf : W f := (W.postcomp_iff f j (W.of_isIso j)).1
    (hn.symm ▸ (W.precomp_iff i g (W.of_isIso i)).2 hg)
  let : (HigherToposTheory.rightMappingSpace a b).KanComplex := HigherToposTheory.rightMappingSpace_kanComplex _ _
  let : (HigherToposTheory.rightMappingSpace a' b').KanComplex := HigherToposTheory.rightMappingSpace_kanComplex _ _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
