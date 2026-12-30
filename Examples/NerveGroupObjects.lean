module

import HigherToposTheory.Chapter7.NerveGroupObjects
import HigherToposTheory.Chapter5.PresheafRecognition
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.GroupTheory.Perm.Fin

/-! # The symmetric group on three letters as a group object of `N(Type)`

The functor `N(Grp (Type)) ⟶ Grp(N(Type))` takes the symmetric group on three letters to a group
object `U` of `N(Type)` in the sense of HTT Definition 7.2.2.1. The set `U([1])` has six elements,
and `U` is not equivalent to the group object given by a commutative group. The category `Type` is
not small, so the example uses the functor for a category in arbitrary universes. -/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial MonObj

namespace NerveGroupObjectsExamples

noncomputable section

/-- The nerve of `D ⥤ AsSmall D`. -/
private def nerveUp (D : Type 1) [Category.{0} D] : nerve D ⟶ nerve (AsSmall.{0} D) where
  app n := ↾fun x ↦ ((AsSmall.up (C := D)).mapComposableArrows n.unop.len).obj x
  naturality _ _ _ := rfl

/-- Isomorphic vertices of the homotopy category of a nerve are isomorphic objects. -/
private theorem nonempty_iso_of_homotopyCategory {D : Type 1} [Category.{0} D]
    {x y : (nerve D) _⦋0⦌} (h : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)) :
    Nonempty (nerveEquiv x ≅ nerveEquiv y) := by
  obtain ⟨e⟩ := h
  have e' := (SSet.Truncated.HomotopyCategory.descOfTruncation
    (𝟙 ((SSet.truncation 2).obj (nerve (AsSmall.{0} D))))).mapIso
      ((mapHomotopyCategory (nerveUp D)).mapIso e)
  exact ⟨AsSmall.down.mapIso e'⟩

/-- The symmetric group on three letters, as a group object in `Type`. -/
private abbrev symmetricThree : Grp (Type) :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- The vertex of `Grp(N(Type))` given by an ordinary group. -/
private abbrev groupVertex (G : Grp (Type)) : (groupObjects (nerve (Type)) : SSet.{1}) _⦋0⦌ :=
  (nerveGrpToGroupObjects (Type)).app (op ⦋0⦌) (nerveEquiv.symm G)

/-- The symmetric group on three letters gives a group object of `N(Type)`. -/
example : IsGroupObject (simplicialObjectVertexEquiv (nerve (Type))
    (groupVertex symmetricThree).1) :=
  (mem_groupObjects_obj_zero_iff _).1 (groupVertex symmetricThree).2

/-- The value in degree `1` of this group object is a set with six elements. -/
example : Nat.card (nerveEquiv ((groupObjectsUnderlying (nerve (Type))).app (op ⦋0⦌)
    (groupVertex symmetricThree))) = 6 := by
  obtain ⟨e⟩ := nonempty_iso_of_homotopyCategory (D := Type)
    ((areHomotopic_nerveGrpToGroupObjects_underlying (Type)).nonempty_iso_app
      (nerveEquiv.symm symmetricThree))
  refine (Nat.card_congr e.toEquiv).trans ?_
  change Nat.card (Equiv.Perm (Fin 3)) = 6
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  rfl

/-- This group object is not equivalent to the group object given by a commutative group. -/
example (A : CommGrp (Type)) :
    ¬ Nonempty (HomotopyCategory.mk (groupVertex symmetricThree) ≅
      HomotopyCategory.mk (groupVertex A.toGrp)) := by
  rintro ⟨e⟩
  have h (G : Grp (Type)) := (areHomotopic_nerveGrpToGroupObjects_comp (Type)).nonempty_iso_app
    (nerveEquiv.symm G)
  obtain ⟨a⟩ := h symmetricThree
  obtain ⟨b⟩ := h A.toGrp
  obtain ⟨i⟩ := nonempty_iso_of_homotopyCategory (D := Grp (Type))
    ⟨a.symm ≪≫ (mapHomotopyCategory (groupObjectsToNerveGrp (Type))).mapIso e ≪≫ b⟩
  let φ : Equiv.Perm (Fin 3) → A.X := i.hom.hom.hom
  have hinj : Function.Injective φ := ((Grp.forget (Type)).mapIso i).toEquiv.injective
  have hmul (x y : Equiv.Perm (Fin 3)) : φ (x * y) = μ[A.X] (φ x, φ y) :=
    congr($(IsMonHom.mul_hom i.hom.hom.hom) (x, y))
  have hcomm (x y : A.X) : μ[A.X] (x, y) = μ[A.X] (y, x) :=
    congr($(IsCommMonObj.mul_comm A.X) (y, x))
  have h' : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 * Equiv.swap 0 1 := hinj (by rw [hmul, hmul, hcomm])
  exact absurd h' (by decide)

end

end NerveGroupObjectsExamples
