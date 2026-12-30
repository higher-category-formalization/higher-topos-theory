module

import HigherToposTheory.Chapter6.RepresentedConeLocality
import HigherToposTheory.Chapter7.WielandCoveringSieveCofinality

/-! The represented-limit criterion applied to a genuine Wieland sieve
monomorphism and its actual colimit, with the represented limit and coherent
cone comparison as inputs. -/

noncomputable section

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LocalEquivalences HigherToposTheory.OrdinaryPresheafDensity
  HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

namespace HigherToposTheory.Examples.RepresentedConeLocality

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev D := WielandObj 2
private abbrev C := presheaves (nerve D)
private def c : (nerve D) _⦋0⦌ := nerveVertex ⟨1⟩
private def cover : Sieve (HomotopyCategory.mk c) :=
  Sieve.generate (Presieve.singleton (homMk (nerve.edgeMk (proj (p := 2) (by decide : 1 ≤ 2)))))

/-- A coherent comparison of actual native cocones detects locality for the original
covering monomorphism, including equivalence of the apex with its true source. -/
example (U F : C _⦋0⦌) (m : Edge U (printedYonedaVertex c))
    (q r : simplicialRightCone (ElementsIndex cover.functor) ⟶ C)
    (hq : IsColimitDiagram q) (hr : IsLimitDiagram (representedCocone F r))
    (htr : ∀ v, IsTruncatedObject 0 (r.app (op ⦋0⦌) v))
    (t : mapHomotopyCategory q ⟶ mapHomotopyCategory r)
    (ht : ∀ k : (ElementsIndex cover.functor) _⦋0⦌, IsIso (t.app (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app _).app (op ⦋0⦌) k))))
    (i : HomotopyCategory.mk (q.app (op ⦋0⦌) (simplicialRightConeVertex _)) ≅ HomotopyCategory.mk U)
    (j : HomotopyCategory.mk (r.app (op ⦋0⦌) (simplicialRightConeVertex _)) ≅
      HomotopyCategory.mk (printedYonedaVertex c))
    (h : t.app (HomotopyCategory.mk (simplicialRightConeVertex _)) ≫ j.hom = i.hom ≫ homMk m) :
    IsLocal {SSet.yonedaEquiv.symm m.edge} F := by
  rw [isLocal_iff_nativePrecomposition]
  intro f hf
  have he : f = SSet.yonedaEquiv.symm m.edge := Set.mem_singleton_iff.1 hf
  subst f
  exact isIso_nativePrecomposition_of_coneComparison F q r hq hr htr t ht m i j h

end HigherToposTheory.Examples.RepresentedConeLocality
