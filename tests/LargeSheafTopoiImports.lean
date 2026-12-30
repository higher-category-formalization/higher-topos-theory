module

import HigherToposTheory.Chapter6.LargeSheafTopoi

/-! The narrow import exposes HTT Remarks 6.3.5.17 (a), (b) and 6.3.5.18 for every ∞-topos, and the
structure fields of the induced geometric morphism. -/

open CategoryTheory HigherToposTheory HigherToposTheory.LargeUniverseToposSheaves

universe u

example : List Lean.Name :=
  [ ``largeSheaves_eq_indObjects
  , ``isColimitDiagram_largeSheaves_ι
  , ``exists_leftAdjoint_largeSheavesPrecomp
  , ``isInfinityTopos_largeSheaves
  , ``preservesSmallColimits_smallToLargeSheaves
  , ``exists_leftAdjoint_largeDirectImage
  , ``areHomotopic_smallToLargeSheaves_largeGeometricMorphism
  ]

/-- The direct images of the induced geometric morphisms compose strictly. -/
example {X Y Z : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    (g : GeometricMorphism.{u, u + 1} Z Y) :
    (largeGeometricMorphism (g.comp f)).pushforward =
      ((largeGeometricMorphism g).comp (largeGeometricMorphism f)).pushforward :=
  largeDirectImage_comp f g
