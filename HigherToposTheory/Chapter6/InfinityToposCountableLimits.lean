module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter5.SmallFunctorCoreColimits

/-!
# Smallness of countably small shapes

For the countable limits and colimits used with
[HTT Lemma 6.5.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=695):
the shapes live in the universe of the topos, but each degree is small at the
presheaf-value bound. That every ∞-topos admits countable limits is
`IsInfinityTopos.admitsCountableLimits`.
-/

public section

open CategoryTheory LeanFormalizations.Quasicategories

universe u v

namespace HigherToposTheory

/-- Countably many nondegenerate simplices give countable degrees, hence
smallness at any specified universe, without changing the diagram shape. -/
theorem small_of_countablySmall {K : SSet.{v}} (hK : IsKappaSmall K (Cardinal.aleph.{v} 1)) :
    FunctorToTypes.Small.{u} K := by
  let : Fact (Cardinal.aleph.{v} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  rintro ⟨⟨n⟩⟩
  refine @Countable.toSmall _ ?_
  rw [← Cardinal.mk_le_aleph0_iff, ← Cardinal.lt_aleph_one_iff,
    ← hasCardinalLT_iff_cardinal_mk_lt]
  exact hasCardinalLT_degree_of_isKappaSmall hK n

end HigherToposTheory
