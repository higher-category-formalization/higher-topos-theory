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

/-!
# Images of simplicial join maps

In a cut of the degreewise join formula from HTT Definition 1.2.8.1,
the image is the product of the two augmented images. This implies
that joining monomorphisms gives a monomorphism.

The proofs adapt [Keima Akasaka's companion module](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/SimplicialJoinMonomorphisms.lean)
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
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨l, q⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
    rw [simplicialJoinDegreeEquiv_map] at hz
    have h := (simplicialJoinDegreeEquiv X' Y' d).injective hz
    have hl : l = k := congrArg Sigma.fst h
    subst l
    have hp := sigma_mk_injective h
    exact ⟨⟨q.1, congrArg Prod.fst hp⟩, ⟨q.2, congrArg Prod.snd hp⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨simplicialJoinDegreeEquiv X Y d ⟨k, (x, y)⟩, ?_⟩
    rw [simplicialJoinDegreeEquiv_map]
    exact congrArg (fun q : simplicialJoinCutTerms X' Y' d k ↦
      simplicialJoinDegreeEquiv X' Y' d ⟨k, q⟩) (Prod.ext hx hy)

private theorem terminalAugmentation_map_injective {X X' : SSet.{u}} (f : X ⟶ X') [Mono f]
    (a : AugmentedSimplexCategoryᵒᵖ) :
    Function.Injective ((terminalAugmentation.map f).app a) := by
  let : Mono (terminalAugmentation.map f) := mono_terminalAugmentation_map f
  exact (mono_iff_injective ((terminalAugmentation.map f).app a)).mp inferInstance

/-- The simplicial join of two monomorphisms is a monomorphism. -/
theorem simplicialJoin_map_mono {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    [Mono f] [Mono g] : Mono (simplicialJoinBifunctor.map (f ×ₘ g)) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  intro z w hz
  obtain ⟨⟨k, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
  obtain ⟨⟨l, q⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective w
  simp only [simplicialJoinDegreeEquiv_map] at hz
  have h := (simplicialJoinDegreeEquiv X' Y' d).injective hz
  have hl : k = l := congrArg Sigma.fst h
  subst l
  have hp := sigma_mk_injective h
  have he : p = q :=
    Prod.ext (terminalAugmentation_map_injective f _ (congrArg Prod.fst hp))
      (terminalAugmentation_map_injective g _ (congrArg Prod.snd hp))
  rw [he]

end HigherToposTheory
