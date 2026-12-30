module

public import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
public import HigherToposTheory.Chapter2.InfinityColimits

/-!
# HTT Theorem 4.2.4.1 as a named statement

[HTT Theorem 4.2.4.1, p. 257](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275).
Let `C` and `I` be fibrant simplicial categories, `F : I → C` a simplicial
functor, and `{η_I : F(I) → C}` a compatible family of maps. Then the following
are equivalent:

1. the maps `η_I` exhibit `C` as a homotopy colimit of `F` in the sense of
   Remark A.3.3.13;
2. the extension `N(I)^▷ → N(C)` of the simplicial nerve of `F` determined by the
   maps `η_I` is a colimit diagram in `N(C)`.

`HomotopyColimitRecognition` states this for small simplicial categories in a
common universe:

* fibrant means that every simplicial Hom is a Kan complex;
* the compatible family is a `StrictEnrichedCocone F`;
* condition (1) is `StrictEnrichedCocone.ExhibitsHomotopyColimit`. For every
  object `W` of `C`, the maps `Map(c.pt, W) → Map(F(x), W)` are compared with the
  strict limit of an injectively fibrant replacement of the enriched presheaf
  `x ↦ Map(F(x), W)` on `I`. This is the homotopy limit in simplicial sets
  required by Remark A.3.3.13;
* the extension in (2) is `StrictEnrichedCocone.nerve`.

Larger categories are covered by instantiating the universe parameter.
`ExhibitsHomotopyColimit` needs a terminal enriched presheaf on `I` for its
injective model, which `hasTerminal_nativePresheaves` supplies.

The statement is proved as `homotopyColimitRecognition` in
`HomotopyColimitRecognitionTheorem`. This module only states it, so that results
which use Theorem 4.2.4.1 can depend on the statement alone.
-/

public section

open CategoryTheory EnrichedCategory Limits SSet

namespace HigherToposTheory

universe u

/-- **HTT Theorem 4.2.4.1**, as a statement. For fibrant small simplicial
categories `I` and `C`, a simplicial functor `F : I → C` and a compatible family
of maps `c` out of its values, `c` exhibits its apex as a homotopy colimit of `F`
(Remark A.3.3.13) exactly when the induced map `N(I)^▷ → N(C)` is a colimit
diagram. -/
@[expose] def HomotopyColimitRecognition : Prop :=
  ∀ {I C : Type u} [SmallCategory I] [SimplicialCategory I] [SmallCategory C]
    [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C} (c : StrictEnrichedCocone F),
    (∀ x y : I, (x ⟶[SSet.{u}] y).KanComplex) → (∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) →
    letI : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u} I)) :=
      hasTerminal_nativePresheaves _
    (c.ExhibitsHomotopyColimit ↔ IsColimitDiagram c.nerve)

end HigherToposTheory
