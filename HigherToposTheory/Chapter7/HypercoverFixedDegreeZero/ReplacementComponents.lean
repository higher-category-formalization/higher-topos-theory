module

public import HigherToposTheory.Chapter7.HypercoverZeroTensor
import all HigherToposTheory.Chapter7.HypercoverGlobalSectionsEndpoint
import all HigherToposTheory.Chapter7.HypercoverZeroTensor
public import HigherToposTheory.Chapter7.HypercoverFixedColimitMate
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter7.HypercoverFiniteRefinement
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import all HigherToposTheory.Chapter6.PullbackStableSaturationRepresentedComponents

/-! The components of the genuine global-sections target come from the
strict local replacement on the original representable. -/

public section

open CategoryTheory Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverFiniteRefinement PullbackStableSaturation
open HypercoverZeroTensor (originalReplacement)

universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

noncomputable section

variable {C : Type u} [SmallCategory C] (X : C)
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

/-- The augmentation target in the universe of the full original colimit. -/
@[expose] def replacementSpaceVertex : spaces.{u + 1} _⦋0⦌ := largeTarget M dM (X := X) K

/-- The actual large Kan coordinate, before adjoining the endpoint edge. -/
def replacementComponents :
    π₀ (spaces.vertexEquiv (replacementSpaceVertex X M dM K)).obj ≃
      π₀ (simplicialPresheafMappingSpace (representableSSet X) (originalReplacement M dM K.obj)) := by
  let U := simplicialPresheafMappingSpace (representableSSet X) (localCoefficient M dM K.obj)
  let A := augmentationValue (localCoefficient M dM K.obj) X
  let i := liftedSpaceValueIso A
  let h := simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit U)
  let w := (isIso_iff_bijective (π₀Functor.map (exInfinityUnit.app U))).1
    (simplicialGeometricWeakEquivalences_invertedBy_components _ h)
  exact ((π₀Functor.mapIso i).toEquiv.trans (uliftComponentEquiv A.obj).symm).trans
    (Equiv.ofBijective _ w).symm

/-- Use the actual global-sections endpoint equivalence to read its components
in the strict replacement chart. -/
def globalSectionsReplacementComponents {B : KanCat.{u + 1}}
    (b : Edge (replacementSpaceVertex X M dM K) (spaces.ofKan B))
    (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge)) :
    π₀ B.obj ≃ π₀ (simplicialPresheafMappingSpace (representableSSet X)
      (originalReplacement M dM K.obj)) := by
  let : IsIso (HomotopyCategory.homMk b) :=
    isIso_homMk_of_edge_eq (Edge.mk' _) b (Equiv.apply_symm_apply _ _) hb
  have w : Function.Bijective (mapπ₀ (spacesHom b).hom) := by
    have he : (fun c => spacesπ₀.map (HomotopyCategory.homMk b) c) = mapπ₀ (spacesHom b).hom :=
      funext (spacesπ₀_map_homMk b)
    rw [← he]
    exact (isIso_iff_bijective _).1 inferInstance
  exact (Equiv.ofBijective _ w).symm.trans (replacementComponents X M dM K)

theorem globalSectionsReplacementComponents_comp {B : KanCat.{u + 1}}
    (b : Edge (replacementSpaceVertex X M dM K) (spaces.ofKan B))
    (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge))
    (c : π₀ (spaces.vertexEquiv (replacementSpaceVertex X M dM K)).obj) :
    globalSectionsReplacementComponents X M dM K b hb (mapπ₀ (spacesHom b).hom c) =
      replacementComponents X M dM K c := by
  unfold globalSectionsReplacementComponents
  exact congrArg (replacementComponents X M dM K)
    ((Equiv.ofBijective (mapπ₀ (spacesHom b).hom) _).symm_apply_apply c)

end

end HigherToposTheory.HoyoisDegreeZero
