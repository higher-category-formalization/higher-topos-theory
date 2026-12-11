/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

Adapted from Keima Akasaka's `SimplicialJoinMonomorphisms.lean`
in lean-formalizations at revision 4b62365a2b2130cb92820c178226c23c0a58192f.
The Book adaptation uses the Book cut blocks and degreewise join.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.SimplicialJoinDegreewise
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import all HigherToposTheory.Chapter1.SimplicialJoinDegreewise
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter1.AugmentedOrdinalCuts
import all LeanFormalizations.Quasicategories.JoinCutIndex

/-!
# Images of simplicial join maps

In a cut of the degreewise join formula from HTT Definition 1.2.8.1,
the image is the product of the two augmented images. This implies
that joining monomorphisms gives a monomorphism.

The Book statements directly reuse [Keima Akasaka's companion module](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/SimplicialJoinMonomorphisms.lean)
under the Apache-2.0 option of its license.
-/

public section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

/-- A simplex of the joined image has both coordinates in their augmented images. -/
theorem simplicialJoin_map_mem_range_iff {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (d : SimplexCategoryᵒᵖ) (k : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1))
    (p : simplicialJoinCutTerms X' Y' d k) :
    simplicialJoinDegreeEquiv X' Y' d ⟨k, p⟩ ∈
        Set.range ((simplicialJoinBifunctor.map (f ×ₘ g)).app d) ↔
      let B := augmentedOrdinalCutBlocks (WithInitial.of d.unop) k
      p.1 ∈ Set.range ((terminalAugmentation.map f).app (op B.1)) ∧
        p.2 ∈ Set.range ((terminalAugmentation.map g).app (op B.2)) := by
  exact LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff f g d k p

/-- The simplicial join of two monomorphisms is a monomorphism. -/
theorem simplicialJoin_map_mono {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    [Mono f] [Mono g] : Mono (simplicialJoinBifunctor.map (f ×ₘ g)) := by
  exact LeanFormalizations.Quasicategories.simplicialJoin_map_mono f g

end HigherToposTheory
