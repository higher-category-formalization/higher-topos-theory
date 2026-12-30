module

import HigherToposTheory.Chapter7.ToposShape.PowerShape
import HigherToposTheory.Chapter7.ToposShape.SheafShape

/-!
The modules on the shape of an ∞-topos give its public names. A geometric morphism from `Y` to `X`
gives a morphism from the shape of `Y` to the shape of `X`, and `proSpaces` unfolds to an opposite.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ToposShape Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``proSpaces, ``quasicategory_proSpaces, ``exists_eq_proVertex, ``isFinal_proVertex_id,
    ``isWeaklyContractible_leftMappingSpace_of_preservesSmallColimits,
    ``exists_isKappaCompactObject, ``isAccessibleFunctor_of_isQuasicategoryLeftAdjoint,
    ``isProSpace_of_isQuasicategoryLeftAdjoint, ``isProSpace_shapeFunctor, ``toposShape,
    ``areHomotopic_inverseImage, ``areHomotopic_pushforward, ``proHomEquiv, ``shapeMap,
    ``proSpaceEdge_map_ι, ``proHomEquiv_homMk, ``shapeMap_eq_proHomEquiv, ``shapeMap_eq_unit,
    ``exists_shapeMap_eq_homMk, ``shapeIso_hom, ``shapeIso_inv,
    ``shapeMap_comp, ``shapeMap_id, ``shapeMap_congr, ``shapeClass_eq_unit,
    ``exists_shapeClass_eq_homMk, ``shapeIso, ``shapeIso_hom_comp_shapeMap,
    ``isShapeEquivalence_iff, ``IsShapeEquivalence.comp,
    ``isShapeEquivalence_of_isFullyFaithful, ``isShapeEquivalence_of_categoricalEquivalences,
    ``nonempty_toposShape_iso_id_iff, ``exists_toposShape_iso_id_iff,
    ``isShapeEquivalence_identityMorphism_iff, ``globalSectionsMorphism,
    ``not_isShapeEquivalence_powerMorphism]

/-- The morphism of shapes has the direction of the geometric morphism. -/
noncomputable example {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} Y X)
    (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    HomotopyCategory.mk (toposShape qY) ⟶ HomotopyCategory.mk (toposShape qX) :=
  shapeMap p qX qY

/-- `Pro(𝒮)` is the opposite of the full subcategory, on the nose. -/
example : proSpaces.{u} = (fullSubcategory _ proSpaceObjects.{u} : SSet.{u + 1}).op := rfl

/-- The public lemmas on `shapeMap` and `proHomEquiv` suffice to read off the natural transformation
behind the morphism of shapes: it is an edge of the full subcategory of `Fun(𝒮, 𝒮)`, with values
given by the unit of `p^* ⊣ p_*`. -/
example {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (p : GeometricMorphism.{u, u + 1} Y X) (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward) (hη : η.IsUnit) :
    ∃ e : Edge (proSpaceFunctorVertex _ (isProSpace_shapeFunctor qX))
        (proSpaceFunctorVertex _ (isProSpace_shapeFunctor (p.comp qX))),
      shapeMap p qX (p.comp qX) = HomotopyCategory.homMk (opEdge e) ∧ ∀ K : spaces.{u} _⦋0⦌,
        ((e.map proSpaceFunctors.{u}.ι).map (evalAtVertex K spaces.{u})).edge =
          ((η.component (qX.inverseImage.app (op ⦋0⦌) K)).map qX.pushforward).edge := by
  obtain ⟨e, he, h⟩ := exists_shapeClass_eq_homMk p qX η hη
  refine ⟨proSpaceEdge _ _ e, ?_, fun K ↦ ?_⟩
  · rw [shapeMap_eq_proHomEquiv, ← proHomEquiv_homMk]
    exact congrArg _ he.symm
  · rw [proSpaceEdge_map_ι]
    exact h K
