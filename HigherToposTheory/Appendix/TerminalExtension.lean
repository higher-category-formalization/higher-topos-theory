module

public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Extension into an object

[HTT Remark A.1.2.1, April 2017, printed p. 789]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=807).
When the target `Y` of `q : X ⟶ Y` is a terminal object of an ordinary category `C`,
the right lifting property of `q` with respect to an arbitrary morphism `p : A ⟶ B`
is equivalent to the extension property of `X` with respect to `p`: every morphism
`a : A ⟶ X` extends along `p` to a morphism `l : B ⟶ X` with `p ≫ l = a`.
-/

@[expose] public section

open CategoryTheory Limits

universe v u

namespace HigherToposTheory
namespace TerminalExtension

variable {C : Type u} [Category.{v} C] {A B X Y : C}

/-- HTT Remark A.1.2.1: an object `X` has the extension property with respect to
`p : A ⟶ B` when every morphism `a : A ⟶ X` extends along `p`. -/
def HasExtensionProperty (X : C) (p : A ⟶ B) : Prop :=
  ∀ a : A ⟶ X, ∃ l : B ⟶ X, p ≫ l = a

/-- The extension property of `X` with respect to `p : A ⟶ B` is literally surjectivity
of precomposition `(B ⟶ X) → (A ⟶ X)` along `p`. -/
theorem hasExtensionProperty_iff_surjective_precomp (X : C) (p : A ⟶ B) :
    HasExtensionProperty X p ↔ Function.Surjective (fun l : B ⟶ X => p ≫ l) :=
  Iff.rfl

/-- When the lower-right corner is terminal, the diagonal of a lifting square is
exactly an extension of its given top arrow. The lower equation uses terminality. -/
def liftEquivExtension {p : A ⟶ B} {q : X ⟶ Y} {a : A ⟶ X} {b : B ⟶ Y}
    (t : IsTerminal Y) (s : CommSq a p q b) :
    s.LiftStruct ≃ {l : B ⟶ X // p ≫ l = a} where
  toFun w := ⟨w.l, w.fac_left⟩
  invFun l := ⟨l.1, l.2, t.hom_ext _ _⟩
  left_inv w := by cases w; rfl
  right_inv l := by cases l; rfl

/-- HTT Remark A.1.2.1: for the actual arrow to any terminal object,
right lifting against `p` is the extension property of `X` with respect to `p`. -/
theorem hasLiftingProperty_iff_hasExtensionProperty (p : A ⟶ B) (q : X ⟶ Y)
    (t : IsTerminal Y) :
    HasLiftingProperty p q ↔ HasExtensionProperty X p := by
  constructor
  · intro h a
    let s : CommSq a p q (t.from B) := ⟨t.hom_ext _ _⟩
    obtain ⟨w⟩ := (h.sq_hasLift s).exists_lift
    exact ⟨w.l, w.fac_left⟩
  · intro h
    constructor
    intro a b s
    obtain ⟨l, hl⟩ := h a
    exact ⟨⟨(liftEquivExtension t s).symm ⟨l, hl⟩⟩⟩

/-- HTT Remark A.1.2.1: for the actual arrow to any terminal object,
right lifting against `p` is surjectivity of precomposition by `p`. -/
theorem hasLiftingProperty_iff_surjective_precomp (p : A ⟶ B) (q : X ⟶ Y)
    (t : IsTerminal Y) :
    HasLiftingProperty p q ↔ Function.Surjective (fun l : B ⟶ X => p ≫ l) :=
  hasLiftingProperty_iff_hasExtensionProperty p q t

/-- The right lifting property against `p` into a terminal object does not depend on
the choice of terminal object `Y`. -/
theorem hasLiftingProperty_iff_of_isTerminal (p : A ⟶ B) {Y₁ Y₂ : C}
    (q₁ : X ⟶ Y₁) (q₂ : X ⟶ Y₂) (t₁ : IsTerminal Y₁) (t₂ : IsTerminal Y₂) :
    HasLiftingProperty p q₁ ↔ HasLiftingProperty p q₂ :=
  (hasLiftingProperty_iff_hasExtensionProperty p q₁ t₁).trans
    (hasLiftingProperty_iff_hasExtensionProperty p q₂ t₂).symm

end TerminalExtension
end HigherToposTheory
