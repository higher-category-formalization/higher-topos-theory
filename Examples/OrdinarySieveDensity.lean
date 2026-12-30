module

import HigherToposTheory.Chapter6.OrdinarySieveDensity
import HigherToposTheory.Chapter7.WielandCoveringSieveCofinality

/-! The canonical density colimit for a genuine sieve monomorphism on the
ordinary Wieland nerve site. -/

noncomputable section

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.OrdinaryPresheafDensity HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

namespace HigherToposTheory.Examples.OrdinarySieveDensity

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def coveredVertex : (nerve (WielandObj 2)) _⦋0⦌ := nerveVertex ⟨1⟩

private def coveringArrow : Edge (nerveVertex (⟨2⟩ : WielandObj 2)) coveredVertex :=
  nerve.edgeMk (proj (p := 2) (by decide : 1 ≤ 2))

private def cover : Sieve (HomotopyCategory.mk coveredVertex) :=
  Sieve.generate (Presieve.singleton (homMk coveringArrow))

/-- A genuine representing monomorphism has a native colimit with the
literal printed Yoneda base and an invertible canonical apex map. -/
example :
    ∃ (U : (presheaves (nerve (WielandObj 2))) _⦋0⦌)
      (m : Edge U (printedYonedaVertex coveredVertex))
      (hm : IsMonomorphism m)
      (hS : SiteSheaves.CorrespondsToSieve (sieveEquivObjectSieve coveredVertex cover)
        (SSet.yonedaEquiv.symm m.edge))
      (q : simplicialRightCone (ElementsIndex cover.functor) ⟶
        printedPresheaves (nerve (WielandObj 2)))
      (hb : simplicialRightConeDiagram.app (ElementsIndex cover.functor) ≫ q =
        printedYonedaFamily (sieveNativeSource cover)),
      IsColimitDiagram q ∧
      ∃ χ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk U,
        IsIso χ ∧ sievePrintedConeLegs cover q hb ≫ (Functor.const _).map χ =
          sieveFactorDiagramNatTrans m cover hm hS := by
  obtain ⟨U, m, hm, hf⟩ := SieveSubobjects.exists_isMonomorphism_forall_iff cover
  have hS := (SieveSubobjects.correspondsToSieve_iff cover m).2 hf
  obtain ⟨q, hb, hq, χ, hi, hχ⟩ := exists_sieveDensityCone_canonical m cover hm hS
  exact ⟨U, m, hm, hS, q, hb, hq, χ, hi, hχ⟩

end HigherToposTheory.Examples.OrdinarySieveDensity
