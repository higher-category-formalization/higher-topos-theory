module

public import HigherToposTheory.Chapter1.NerveEnrichedCat
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Group.End

/-! # Directed and invertible 2-cells in the original mapping nerves -/
@[expose] public section

open CategoryTheory HigherToposTheory.NerveEnrichedCat
open scoped Simplicial
namespace HigherToposTheory.NerveEnrichedCatExamples

def start : Fin 1 ⥤ Fin 2 := (CategoryTheory.Functor.const (Fin 1)).obj 0
def finish : Fin 1 ⥤ Fin 2 := (CategoryTheory.Functor.const (Fin 1)).obj 1
def forward : start ⟶ finish :=
  (CategoryTheory.Functor.const (Fin 1)).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

theorem no_reverse : IsEmpty (finish ⟶ start) :=
  ⟨fun β => (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (β.app 0))⟩

theorem no_inverse_edge : IsEmpty ((nerve (Fin 1 ⥤ Fin 2)).Edge
    (nerveEquiv.symm finish) (nerveEquiv.symm start)) :=
  ⟨fun e => no_reverse.false (nerve.homEquiv e)⟩

abbrev Sym₂ := Equiv.Perm (Fin 2)
def flip : SingleObj.star Sym₂ ⟶ SingleObj.star Sym₂ := Equiv.swap (0 : Fin 2) 1
def based : Fin 1 ⥤ SingleObj Sym₂ :=
  (CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star Sym₂)
def flipTransform : based ⟶ based := (CategoryTheory.Functor.const (Fin 1)).map flip

theorem flip_ne_id : flipTransform ≠ 𝟙 based := by
  intro h
  have q : (Equiv.swap (0 : Fin 2) 1 : Sym₂) = 1 := congrArg (fun f : based ⟶ based => f.app 0) h
  exact (by decide : ¬ (1 : Fin 2) = 0) (Equiv.congr_fun q 0)

theorem flip_has_inverse_triangles :
    ∃ β : based ⟶ based,
      Nonempty (SSet.Edge.CompStruct (nerve.edgeMk flipTransform) (nerve.edgeMk β) (nerve.edgeMk (𝟙 based))) ∧
      Nonempty (SSet.Edge.CompStruct (nerve.edgeMk β) (nerve.edgeMk flipTransform) (nerve.edgeMk (𝟙 based))) := by
  apply (invertible_twoCell_iff (A := Cat.of (Fin 1)) (B := Cat.of (SingleObj Sym₂)) flipTransform).2
  intro X
  change IsIso flip
  infer_instance

/-- The actual nonidentity swap gives both inverse triangles, independently of
the pointwise invertibility implication. -/
theorem flip_actual_triangles_pointwise :
    ∀ X, IsIso (flipTransform.app X) := by
  have h : flipTransform ≫ flipTransform = 𝟙 based := by
    apply NatTrans.ext
    funext X
    change Equiv.swap (0 : Fin 2) 1 * Equiv.swap (0 : Fin 2) 1 = 1
    exact Equiv.swap_mul_self _ _
  exact (invertible_twoCell_iff (A := Cat.of (Fin 1)) (B := Cat.of (SingleObj Sym₂))
    flipTransform).1 ⟨flipTransform, (vertical_iff ..).2 h, (vertical_iff ..).2 h⟩

/-- The actual forward edge in the walking arrow cannot have pointwise inverse. -/
theorem forward_not_pointwise_invertible :
    ¬ (∀ X, IsIso (forward.app X)) := by
  intro h
  obtain ⟨β, _, _⟩ :=
    (invertible_twoCell_iff (A := Cat.of (Fin 1)) (B := Cat.of (Fin 2)) forward).2 h
  exact no_reverse.false β

end HigherToposTheory.NerveEnrichedCatExamples
