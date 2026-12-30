module

import HigherToposTheory.Chapter6.SmallSheavesOnTopos

/-! The narrow import exposes HTT Notation 6.3.5.16 and Remark 6.3.5.17 for every ∞-topos. -/

open CategoryTheory SSet HigherToposTheory HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms (limitPreservingFunctors)

universe u

example : List Lean.Name :=
  [ ``preservesSmallLimits_uliftFunctor_map_iff
  , ``isFullyFaithful_presheavesValueLift
  , ``presheavesValueLift_mem_largeSheaves_iff
  , ``isFullyFaithful_smallSheavesInclusion
  , ``isFullyFaithful_yonedaToSmallSheaves
  , ``categoricalEquivalences_yonedaToSmallSheaves
  , ``preservesSmallColimits_smallSheavesInclusion
  , ``isInfinityTopos_largeSheaves
  ]

/-- The Yoneda embedding takes values in the sheaves of Notation 6.3.5.16 with values in the
∞-category of small spaces, and becomes the locally small Yoneda embedding in presheaves. -/
example (X : SSet.{u + 1}) [X.Quasicategory] (hX : IsLocallySmallQuasicategory.{u, u + 1} X) :
    ∃ y : X ⟶ (limitPreservingFunctors.{u} X spaces.{u} : SSet.{u + 1}),
      y ≫ (limitPreservingFunctors.{u} X spaces.{u}).ι = locallySmallYonedaEmbedding X hX :=
  ⟨yonedaToSmallSheaves X hX, by simp⟩
