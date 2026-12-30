module

public import HigherToposTheory.Chapter4.HomotopyColimitRecognition
public import HigherToposTheory.Chapter4.OriginalStrictConeRecognitionTheorem

/-!
# HTT Theorem 4.2.4.1 for a simplicial index

[HTT Theorem 4.2.4.1, p. 257](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275).
Let `C` and `I` be fibrant simplicial categories, `F : I → C` a simplicial functor
and `{η_I : F(I) → C}` a compatible family of maps. The maps `η_I` exhibit `C` as a
homotopy colimit of `F` exactly when the extension `N(I)^▷ → N(C)` of the simplicial
nerve of `F` determined by them is a colimit diagram in `N(C)`.

`homotopyColimitRecognition` proves the named statement `HomotopyColimitRecognition`:

* `I` and `C` are small simplicial categories in one universe, and every simplicial
  Hom of each is a Kan complex. The index `I` is an arbitrary fibrant simplicial
  category; its Homs need not be discrete;
* condition (1), `StrictEnrichedCocone.ExhibitsHomotopyColimit`, is the test of
  Remark A.3.3.13 on mapping complexes. For each object `W` of `C`, the map from
  `Map(C, W)` to the strict limit of an injectively fibrant replacement of the
  presheaf `x ↦ Map(F(x), W)` on `I` is a weak equivalence;
* condition (2) is `IsColimitDiagram c.nerve`.

The proof is `StrictEnrichedCocone.isColimitDiagram_nerve_iff_exhibitsHomotopyColimit`,
ported from Book PR #1343. It follows the printed proof on p. 259. The cocone
`N(I)^▷ → N(C)` is a colimit diagram exactly when postcomposition with it gives
equivalences of mapping spaces (Lemma 4.2.4.3). This mapping-space test is then
compared with the corresponding test in the injective model structure on enriched
presheaves on `I`. The latter says that the canonical map `β` into the limit of
the replacement is a weak equivalence, which is condition (1). The printed proof
takes the second comparison from Proposition 4.2.4.4, which is refuted as printed
(Hub #3400). The ported proof replaces it with comparisons proved for the diagrams
that occur there.

The printed proof on p. 259 cites the two conditions of the theorem in the opposite
order (source erratum Hub #3387): the reformulation by Lemma 4.2.4.3 starts from the
colimit diagram, condition (2), and the weak equivalence `β` is the homotopy colimit
condition (1). The statement here is the printed one: (1) is the homotopy colimit
and (2) is the colimit diagram.

Larger categories are covered by instantiating the universe parameter.
-/

public section

open CategoryTheory EnrichedCategory Limits SSet

namespace HigherToposTheory

universe u

/-- **HTT Theorem 4.2.4.1.** For fibrant small simplicial categories `I` and `C`, a
simplicial functor `F : I → C` and a compatible family of maps `c` out of its values,
`c` exhibits its apex as a homotopy colimit of `F` (Remark A.3.3.13) exactly when the
induced map `N(I)^▷ → N(C)` is a colimit diagram. The proof is ported from Book
PR #1343. -/
theorem homotopyColimitRecognition : HomotopyColimitRecognition.{u} :=
  fun c hI hC ↦ (c.isColimitDiagram_nerve_iff_exhibitsHomotopyColimit hC hI).symm

end HigherToposTheory
