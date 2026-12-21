module

import HigherToposTheory.Chapter7.OrdinaryGroupObjects
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Group objects in the nerve of `AsSmall Type`

Witnesses for `HigherToposTheory.Chapter7.OrdinaryGroupObjects`, the reduction of group objects
of `N(C)` given by ordinary simplicial objects to ordinary limit conditions.

1. The constant simplicial object at `PUnit` gives a group object of `N(AsSmall Type)`: its
   degree-zero term is terminal, and every face fan has terminal cone point and terminal factors.
2. The constant simplicial object at `Bool` gives a simplicial object that is not a group object,
   because `Bool` is not terminal.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open scoped Simplicial

namespace OrdinaryGroupObjectsExamples

noncomputable section

/-- Types of the lowest universe, as a small category in `Type 1`. -/
private abbrev Ty := AsSmall.{1} (Type)

private abbrev up : Type ⥤ Ty := ((AsSmall.equiv (C := Type)) : Type ≌ AsSmall.{1} Type).functor

private def isTerminalPUnit : IsTerminal (up.obj PUnit) :=
  IsTerminal.isTerminalObj up _ Types.isTerminalPUnit

/-- A cone with terminal cone point over a diagram of terminal objects is a limit. -/
private def isLimitOfTerminal {J : Type 1} [SmallCategory J] {F : J ⥤ Ty} (c : Cone F)
    (hpt : IsTerminal c.pt) (hF : ∀ j, IsTerminal (F.obj j)) : IsLimit c where
  lift s := hpt.from s.pt
  fac _ j := (hF j).hom_ext _ _
  uniq _ _ _ := hpt.hom_ext _ _

/-! ### 1. The constant simplicial object at the terminal object -/

private abbrev constPUnit : SimplicialObject Ty := (Functor.const _).obj (up.obj PUnit)

private theorem isGroupObject_constPUnit : IsGroupObject (nerveSimplicialObject constPUnit) := by
  refine (isGroupObject_nerveSimplicialObject_iff _).2 ⟨⟨isTerminalPUnit⟩, fun n S T s _ h ↦ ?_⟩
  refine ⟨isLimitOfTerminal _ ?_ ?_⟩
  · rw [joinCone_pt, faceFanFunctor_obj_left]
    exact isTerminalPUnit
  · rintro ⟨⟨_ | _⟩⟩
    · change IsTerminal ((faceFanFunctor constPUnit S T s h).obj (Join.right _))
      rw [faceFanFunctor_obj_left_face]
      exact isTerminalPUnit
    · change IsTerminal ((faceFanFunctor constPUnit S T s h).obj (Join.right _))
      rw [faceFanFunctor_obj_right_face]
      exact isTerminalPUnit

/-! ### 2. The constant simplicial object at `Bool` -/

private abbrev constBool : SimplicialObject Ty := (Functor.const _).obj (up.obj Bool)

private theorem not_isTerminal_bool : IsEmpty (IsTerminal (up.obj Bool)) := by
  refine ⟨fun h ↦ ?_⟩
  have e := congrArg (fun f ↦ AsSmall.down.map f)
    (h.hom_ext (𝟙 (up.obj Bool)) (up.map (TypeCat.ofHom fun _ ↦ true)))
  have e' := ConcreteCategory.congr_hom e false
  exact Bool.noConfusion e'

private theorem not_isGroupObject_constBool :
    ¬ IsGroupObject (nerveSimplicialObject constBool) :=
  fun h ↦ not_isTerminal_bool.false ((isGroupObject_nerveSimplicialObject_iff _).1 h).1.some

end

end OrdinaryGroupObjectsExamples
