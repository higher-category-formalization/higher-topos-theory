module

import HigherToposTheory.Chapter7.WielandPointedMapping
import HigherToposTheory.Chapter7.WielandLoopMappingComparison

/-!
The based classifying-space test for the point holds for a proper cover.
The period-four circle gives distinct vertices of the strict mapping fiber:
the identity loop and the constant loop.
-/

noncomputable section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.PointedCompactOpen HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

namespace HigherToposTheory.Examples.WielandPointedMapping

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The point has a contractible based mapping space out of every
classifying space, including the kernel of period eight to period two. -/
example : IsWeaklyContractible
    (pointedMappingFiber _ cgPoint (deckClassifyingVertex 2 (show 1 ≤ 3 by decide))
      (PUnit.unit : PUnit.{1})) := by
  apply (deckPointedMappingFiber_weaklyContractible_iff 2 cgPoint _ _).2
  let X := toTop.obj (nerve (SingleObj (singularCoverGroup 2 (show 1 ≤ 3 by decide))))
  let b := PointedCompactOpen.realizedVertex _ (deckClassifyingVertex 2 (show 1 ≤ 3 by decide))
  let y : cgForgetToTop.obj cgPoint := PUnit.unit
  let f := TopCat.const (X := basedMaps b y) (Y := TopCat.of PUnit.{1}) PUnit.unit
  let : IsIso f := by
    refine ⟨⟨TopCat.const (⟨ContinuousMap.const X y, rfl⟩ : basedMaps b y), ?_, ?_⟩⟩
    · apply TopCat.ext
      intro g
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      exact Subsingleton.elim (α := PUnit.{1}) _ _
    · apply TopCat.ext
      intro t
      exact Subsingleton.elim (α := PUnit.{1}) _ _
  exact isWeakHomotopyEquivalence_of_isIso f

private abbrev circle := (wielandCircleFunctor 2).obj ⟨2⟩
private abbrev circlePoint : circle := (0 : wielandCircle 2 2)

/-- Distinct ordinary based loops give distinct simplicial vertices under
the actual comparison. This assertion concerns vertices before homotopy. -/
example : Nontrivial
    ((pointedMappingFiber simplicialCircle (wielandCircleCG 2 2) circleBaseVertex
      (0 : wielandCircle 2 2)) _⦋0⦌) := by
  let e := periodBasedMappingIso 2 (wielandCircleCG 2 2) 2 (0 : wielandCircle 2 2)
  let a : basedMaps circlePoint circlePoint := ⟨ContinuousMap.id _, rfl⟩
  let b : basedMaps circlePoint circlePoint := ⟨ContinuousMap.const _ circlePoint, rfl⟩
  let i := (TopCat.toSSetObj₀Equiv (X := basedMaps circlePoint circlePoint)).symm.trans
    (e.app (op ⦋0⦌)).toEquiv
  refine ⟨⟨i a, i b, fun h => ?_⟩⟩
  have he := congrArg (fun g : basedMaps circlePoint circlePoint => g.val ((1 : ℝ) : wielandCircle 2 2))
    (i.injective h)
  change ((1 : ℝ) : AddCircle ((2 : ℝ) ^ 2)) = 0 at he
  let : Fact (0 < (2 : ℝ) ^ 2) := ⟨by norm_num⟩
  exact one_ne_zero ((AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (1 : ℝ) ∈ Set.Ico 0 ((2 : ℝ) ^ 2))).1 he)

end HigherToposTheory.Examples.WielandPointedMapping
