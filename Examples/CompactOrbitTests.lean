module

public import HigherToposTheory.Chapter7.CompactOrbitTests
public import Mathlib.CategoryTheory.Category.Preorder

/-! A non-injective equivariant transition creates a new common fixed point. -/

@[expose] public section
section Noninjective
open CategoryTheory Limits Set
namespace HigherToposTheory.CompactOrbitTests.Examples
def twoObj {C : Type*} (A B : C) : Bool → C
  | false => A
  | true => B

def twoMap {C : Type*} [Category C] {A B : C} (p : A ⟶ B) {i j : Bool}
    (f : i ⟶ j) : twoObj A B i ⟶ twoObj A B j := by
  cases i <;> cases j
  · exact 𝟙 A
  · exact p
  · exact False.elim ((by decide : ¬ true ≤ false) (leOfHom f))
  · exact 𝟙 B

def twoDiagram {C : Type*} [Category C] {A B : C} (p : A ⟶ B) : Bool ⥤ C where
  obj := twoObj A B
  map := twoMap p
  map_id i := by cases i <;> rfl
  map_comp {i j k} f g := by
    cases i <;> cases j <;> cases k <;> first | exact False.elim ((by decide : ¬ true ≤ false) (leOfHom f)) | exact False.elim ((by decide : ¬ true ≤ false) (leOfHom g)) | simp [twoObj, twoMap]

/-- Two stage 0 points, exchanged by a genuine permutation, are identified at stage 1. -/
abbrev H := Equiv.Perm Bool
def permAction : SingleObj H ⥤ Type where
  obj _ := Bool
  map σ := ↾(fun b : Bool => Equiv.toFun (show Equiv.Perm Bool from σ) b)
  map_id _ := rfl
  map_comp _ _ := rfl
abbrev trivialAction := (Functor.const (SingleObj H)).obj PUnit.{1}
def collapse : permAction ⟶ trivialAction := SingleObj.natTrans (↾fun _ => PUnit.unit) (by intros; rfl)
def D := twoDiagram collapse

example : ¬ Function.Injective (fun x : (underlying D).obj false =>
    (underlying D).map (homOfLE (show false ≤ true by decide)) x) := by
  intro h
  have e : (true : Bool) = false := h (a₁ := true) (a₂ := false) rfl
  exact Bool.noConfusion e

example : IsEmpty ((fixedDiagram (underlying D) (opAt D) (Set.univ : Set H)).obj false) := by
  refine ⟨fun ⟨x,hx⟩ => ?_⟩
  have hx' := hx (Equiv.swap false true) (Set.mem_univ _)
  change (Equiv.swap false true) x = x at hx'
  cases x <;> simp at hx'

example : Nonempty ((fixedDiagram (underlying D) (opAt D) (Set.univ : Set H)).obj true) :=
  ⟨⟨PUnit.unit, fun _ _ => rfl⟩⟩

local instance : TopologicalSpace H := ⊥
local instance : DiscreteTopology H := ⟨rfl⟩
theorem finiteH : Finite H :=
  Finite.of_injective (fun σ : H => (σ.toFun false, σ.toFun true)) (by
    intro σ τ h
    ext b
    cases b
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h)
theorem compactH : IsCompact (Set.univ : Set H) := by
  let := finiteH
  exact (Set.toFinite _).isCompact
theorem hContinuous : ContinuousDiscrete D := by
  intro i x
  let : TopologicalSpace ((underlying D).obj i) := ⊥
  exact continuous_of_discreteTopology
/-- The fixed point in the colimit really appears at the second stage even
though no point of the original orbit was fixed. -/
theorem fixed_after_collapse : IsIso (fixedComparison D (Set.univ : Set H)) ∧
    Nonempty {x : colimit (underlying D) // ∀ g : H, colimOp D g x = x} := by
  refine ⟨isIso_fixedComparison D hContinuous _ compactH, ?_⟩
  refine ⟨⟨colimit.ι (underlying D) true PUnit.unit, fun g => ?_⟩⟩
  exact equivariant_inclusion D g true PUnit.unit

end HigherToposTheory.CompactOrbitTests.Examples
end Noninjective
