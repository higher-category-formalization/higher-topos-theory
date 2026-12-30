module

public import HigherToposTheory.Chapter6.FiniteLimitCoconeUniversal
public import HigherToposTheory.Chapter6.FiniteLimitCompletionFromRelations
public import HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter4.CombinatorialModelNerveLimits

/-!
# HTT Lemma 6.3.4.4: small colimits in `Cat∞ˡᵉˣ`

[HTT Lemma 6.3.4.4, pp. 611–612](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=629).
The ∞-category `Cat∞ˡᵉˣ` of HTT Definition 6.3.4.3 (`LeftExactInfinityCategories.catInfinityLex`)
admits small colimits. Following the printed proof, a small diagram `p : J → Cat∞ˡᵉˣ` has a
colimit `C` in `Cat∞` (HTT Corollary 4.2.4.8, `exists_small_colimitDiagram_catInfinity`).
Applying HTT Lemma 6.3.4.2 to opposites at `κ = ω`
(`hasFiniteLimitCompletionsWithRelations`), with the images in `C` of the finite limit cones of
the `p(j)`, gives a functor `C → C'` into an ∞-category with finite limits. The resulting cocone
`J▷ → Cat∞ˡᵉˣ` with apex `C'` is a colimit diagram in `Cat∞ˡᵉˣ`
(`exists_colimitDiagram_catInfinityLex_of_completion`).

* `catInfinityLex_admitsSmallColimits_of_catInfinity`: the reduction to small colimits in `Cat∞`.
* `catInfinityLex_admitsSmallColimits`: **HTT Lemma 6.3.4.4**.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

/-- The colimit assertion of HTT Lemma 6.3.4.4, reduced to small colimits in `Cat∞`. -/
theorem catInfinityLex_admitsSmallColimits_of_catInfinity
    (h : PresheafAmbient.AdmitsSmallColimits.{u,u+1} catInfinity.{u}) :
    PresheafAmbient.AdmitsSmallColimits.{u,u+1} (catInfinityLex.{u} : SSet.{u+1}) := by
  intro J hJ p
  let : Small.{u} (J _⦋0⦌) := hJ (op ⦋0⦌)
  obtain ⟨c, hc, hColim⟩ := h (p ≫ catInfinityLex.{u}.ι)
  exact exists_colimitDiagram_catInfinityLex_of_completion hasFiniteLimitCompletionsWithRelations
    ⟨c, hc, hColim⟩

/-- **HTT Lemma 6.3.4.4.** The ∞-category `Cat∞ˡᵉˣ` of small ∞-categories which admit finite
limits and left exact functors between them (HTT Definition 6.3.4.3) admits small colimits:
every diagram `p : J → Cat∞ˡᵉˣ` indexed by a small simplicial set `J` extends to a colimit
diagram `J▷ → Cat∞ˡᵉˣ`. -/
theorem catInfinityLex_admitsSmallColimits :
    PresheafAmbient.AdmitsSmallColimits.{u,u+1} (catInfinityLex.{u} : SSet.{u+1}) :=
  catInfinityLex_admitsSmallColimits_of_catInfinity fun p ↦ exists_small_colimitDiagram_catInfinity p

end HigherToposTheory.FiniteLimitColimit
