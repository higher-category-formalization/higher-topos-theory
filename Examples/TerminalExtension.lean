module

import HigherToposTheory.Appendix.TerminalExtension
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Witnesses for the extension property into a terminal object

Concrete positive, negative, non-canonical terminal, and non-terminal target witnesses
for HTT Remark A.1.2.1 (`HigherToposTheory.Appendix.TerminalExtension`).
-/

open CategoryTheory Limits

namespace TerminalExtensionExamples

open HigherToposTheory.TerminalExtension

abbrev fold : Bool ⟶ (PUnit : Type) := TypeCat.ofHom fun _ => PUnit.unit
abbrev tip : PUnit ⟶ Bool := TypeCat.ofHom fun _ => false
abbrev pt (X : Type) : X ⟶ (PUnit : Type) := Types.isTerminalPUnit.from X

/-- `Fin 1` is a non-canonical terminal object in `Type`. -/
def isTerminalFinOne : IsTerminal (Fin 1 : Type) :=
  IsTerminal.ofUniqueHom (fun _ => TypeCat.ofHom fun _ => 0) fun _ _ => by
    ext x
    omega

/-- Either Boolean value on the marked point extends across the inclusion. -/
theorem alongTip : HasLiftingProperty tip (pt Bool) := by
  apply (hasLiftingProperty_iff_surjective_precomp _ _ Types.isTerminalPUnit).2
  intro a
  exact ⟨TypeCat.ofHom (fun _ => a PUnit.unit), by ext ⟨⟩; rfl⟩

/-- The same witness expressed directly via `HasExtensionProperty`. -/
theorem alongTip_extension : HasExtensionProperty Bool tip :=
  (hasLiftingProperty_iff_hasExtensionProperty _ _ Types.isTerminalPUnit).1 alongTip

/-- Independence of the chosen terminal target: `Fin 1` yields the same lifting property. -/
theorem alongTip_finOne : HasLiftingProperty tip (isTerminalFinOne.from Bool) :=
  (hasLiftingProperty_iff_of_isTerminal tip (pt Bool) (isTerminalFinOne.from Bool)
    Types.isTerminalPUnit isTerminalFinOne).1 alongTip

/-- Explicit check that `liftEquivExtension` preserves the diagonal on a concrete square. -/
example :
    let s : CommSq tip tip (pt Bool) (pt Bool) := ⟨Types.isTerminalPUnit.hom_ext _ _⟩
    ((liftEquivExtension Types.isTerminalPUnit s).symm ⟨𝟙 Bool, by simp⟩).l = 𝟙 Bool :=
  rfl

/-- Folding identifies two points that the original map distinguishes. -/
theorem notAlongFold : ¬ HasLiftingProperty fold (pt Bool) := by
  intro h
  obtain ⟨l, hl⟩ := (hasLiftingProperty_iff_surjective_precomp _ _ Types.isTerminalPUnit).1 h (𝟙 Bool)
  have hf : l PUnit.unit = false := ConcreteCategory.congr_hom hl false
  have ht : l PUnit.unit = true := ConcreteCategory.congr_hom hl true
  exact Bool.noConfusion (hf.symm.trans ht)

/-- Direct negation of `HasExtensionProperty` for `fold`. -/
theorem notAlongFold_extension : ¬ HasExtensionProperty Bool fold := fun h =>
  notAlongFold ((hasLiftingProperty_iff_hasExtensionProperty _ _ Types.isTerminalPUnit).2 h)

/-- Without terminality, surjectivity of precomposition alone misses the bottom equation:
every map to `PUnit` extends over `tip`, but `tip` cannot lift against itself. -/
theorem nonterminalTarget :
    Function.Surjective (fun l : Bool ⟶ (PUnit : Type) => tip ≫ l) ∧
      ¬ HasLiftingProperty tip tip := by
  constructor
  · intro a
    exact ⟨pt Bool, Types.isTerminalPUnit.hom_ext _ _⟩
  · intro h
    let s : CommSq (𝟙 (PUnit : Type)) tip tip (𝟙 Bool) := ⟨by simp⟩
    obtain ⟨w⟩ := (h.sq_hasLift s).exists_lift
    have he := ConcreteCategory.congr_hom w.fac_right (true : Bool)
    change false = true at he
    exact Bool.noConfusion he

end TerminalExtensionExamples
