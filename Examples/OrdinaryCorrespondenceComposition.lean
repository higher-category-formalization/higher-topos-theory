module

import HigherToposTheory.Chapter2.OrdinaryCorrespondencePushout
import Mathlib.Order.Fin.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.Nat.Defs

/-!
Two categories over `[2]` for the comparison map `α : G ∘ F → H` of HTT §2.3.1 (p. 98).

* The inclusion of `[1]` into `[2]` that skips the middle vertex. Its middle fiber is empty, so
  the coend `G ∘ F` is empty, while there is an arrow from the fiber over `0` to the fiber over
  `2`. The map `α` is not surjective, hence not an isomorphism: "the map α need not be an
  isomorphism".
* The identity of `[2]`. Every arrow from `0` to `2` factors through `1`, and `α` is an
  isomorphism.

The last example evaluates the comparison map of the one-object category of the multiplicative
monoid `ℕ` on a generator of the coend.
-/

open CategoryTheory Opposite
open HigherToposTheory.OrdinaryCorrespondence

namespace HigherToposTheory.Examples.OrdinaryCorrespondenceComposition

/-- The functor `[1] → [2]` with image `{0, 2}`. -/
def skipMiddle : Fin 2 ⥤ Fin 3 := (Fin.succAboveOrderEmb 1).monotone.functor

instance : IsEmpty (TripleFiber skipMiddle 1) :=
  ⟨fun x => Fin.succAbove_ne 1 x.obj x.property⟩

/-- The source of the arrow of `[1]`, in the fiber over `0`. -/
def skipSource : TripleFiber skipMiddle 0 := ⟨0, rfl⟩

/-- The target of the arrow of `[1]`, in the fiber over `2`. -/
def skipTarget : TripleFiber skipMiddle 2 := ⟨1, rfl⟩

/-- The comparison map of `skipMiddle` is not surjective at the arrow of `[1]`. -/
theorem compositionMap_skipMiddle_not_surjective :
    ¬ Function.Surjective ((compositionMap skipMiddle).app (op skipSource, skipTarget)) := by
  intro h
  obtain ⟨k, -⟩ := h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  exact (isEmpty_compObj (tripleHom skipMiddle 0 1) (tripleHom skipMiddle 1 2)
    skipSource skipTarget).false k

/-- The comparison map `α : G ∘ F → H` of a category over `[2]` need not be an isomorphism. -/
theorem compositionMap_skipMiddle_not_isIso : ¬ IsIso (compositionMap skipMiddle) := by
  intro h
  have h' : IsIso ((compositionMap skipMiddle).app (op skipSource, skipTarget)) := inferInstance
  exact compositionMap_skipMiddle_not_surjective ((isIso_iff_bijective _).1 h').2

/-- For the identity of `[2]` the coend has at most one element. -/
theorem subsingleton_compObj_id (x : TripleFiber (𝟭 (Fin 3)) 0) (z : TripleFiber (𝟭 (Fin 3)) 2) :
    Subsingleton (CompObj (tripleHom (𝟭 (Fin 3)) 0 1) (tripleHom (𝟭 (Fin 3)) 1 2) x z) :=
  ⟨fun a b => by
    induction a using compObj_induction with
    | _ d m n =>
      induction b using compObj_induction with
      | _ d' m' n' =>
        obtain ⟨d, hd⟩ := d
        obtain ⟨d', hd'⟩ := d'
        obtain rfl : d = d' := hd.trans hd'.symm
        obtain rfl : m = m' := Subsingleton.elim (α := x.obj ⟶ d) m m'
        obtain rfl : n = n' := Subsingleton.elim (α := d ⟶ z.obj) n n'
        rfl⟩

/-- For the identity of `[2]` the comparison map is an isomorphism. -/
theorem compositionMap_id_isIso : IsIso (compositionMap (𝟭 (Fin 3))) := by
  have : ∀ x, IsIso ((compositionMap (𝟭 (Fin 3))).app x) := fun x => by
    rw [isIso_iff_bijective]
    refine ⟨fun a b _ => (subsingleton_compObj_id x.1.unop x.2).elim a b, fun f => ?_⟩
    have h0 : (x.1.unop.obj : Fin 3) ≤ 1 := by
      have := x.1.unop.property
      change x.1.unop.obj = 0 at this
      rw [this]
      decide
    have h2 : (1 : Fin 3) ≤ x.2.obj := by
      have := x.2.property
      change x.2.obj = 2 at this
      rw [this]
      decide
    exact ⟨compMk _ _ (d := ⟨1, rfl⟩) (homOfLE h0) (homOfLE h2),
      Subsingleton.elim (α := x.1.unop.obj ⟶ x.2.obj) _ _⟩
  exact NatIso.isIso_of_isIso_app _

/-- All objects of the one-object category of the multiplicative monoid `ℕ`. -/
abbrev allObjects : ObjectProperty (SingleObj ℕ) := fun _ => True

/-- The object of the one-object category, in the full subcategory on all objects. -/
abbrev star : (allObjects).FullSubcategory := ⟨SingleObj.star ℕ, trivial⟩

/-- An arrow of the one-object category, as an element of its hom correspondence. -/
abbrev arrow (k : ℕ) : (homCorrespondence allObjects allObjects).obj (op star, star) := k

/-- The comparison map sends the class of a pair of arrows to their composite, here a product. -/
example :
    homComp allObjects allObjects allObjects star star (compMk _ _ (arrow 2) (arrow 3)) =
      (6 : ℕ) :=
  rfl

end HigherToposTheory.Examples.OrdinaryCorrespondenceComposition
