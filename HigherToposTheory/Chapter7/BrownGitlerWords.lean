module

public import HigherToposTheory.Chapter7.WielandSquareWords
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Brown–Gitler modules by evaluation on words

For the Sullivan argument in the Wieland example (HTT Warning 7.2.2.31), we
construct the graded vector space underlying the prime-two Brown–Gitler module
`J(n)`. Although the source modules range over a large type, each grade lies
in the small space of functions from words to the ground field.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.BrownGitler

/-- Record the values of a degree-`n` functional after every word of squares. -/
def record (n : ℕ) (M : UnstableModule) (φ : M.grade n →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) : M.grade k →ₗ[ZMod 2] (List ℕ → ZMod 2) :=
  LinearMap.pi fun w => φ.comp (word k n w M)

/-- The degree-`k` part of `J(n)` is spanned by records from all unstable modules. -/
def grade (n k : ℕ) : Submodule (ZMod 2) (List ℕ → ZMod 2) :=
  Submodule.span (ZMod 2) {f | ∃ (M : UnstableModule) (φ : M.grade n →ₗ[ZMod 2] ZMod 2)
    (x : M.grade k), record n M φ k x = f}

/-- A functional determines a graded linear map into the span of records. -/
def lift (n : ℕ) (M : UnstableModule) (φ : M.grade n →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) : M.grade k →ₗ[ZMod 2] grade n k :=
  (record n M φ k).codRestrict (grade n k) fun x =>
    Submodule.subset_span ⟨M, φ, x, rfl⟩

theorem lift_apply (n : ℕ) (M : UnstableModule) (φ : M.grade n →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (x : M.grade k) (w : List ℕ) :
    (lift n M φ k x).val w = φ (word k n w M x) := rfl

/-- Reduce a property of elements of a grade to lifted elements and linear combinations. -/
theorem grade_induction (n k : ℕ) {P : grade n k → Prop}
    (x : grade n k)
    (gen : ∀ (M : UnstableModule) (φ : M.grade n →ₗ[ZMod 2] ZMod 2) (y : M.grade k),
      P (lift n M φ k y))
    (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : ZMod 2) x, P x → P (c • x)) : P x := by
  refine Submodule.span_induction (p := fun y hy => P ⟨y, hy⟩) ?_ zero ?_ ?_ x.property
  · rintro _ ⟨M, φ, y, rfl⟩
    exact gen M φ y
  · exact fun x y hx hy => add ⟨x, hx⟩ ⟨y, hy⟩
  · exact fun c x hx => smul c ⟨x, hx⟩

/-- Words are written outermost first, so the new square goes on the right. -/
def sq (n i k : ℕ) : grade n k →ₗ[ZMod 2] grade n (k + i) :=
  let shift : grade n k →ₗ[ZMod 2] (List ℕ → ZMod 2) :=
    { toFun := fun x w => x.val (w ++ [i])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  shift.codRestrict (grade n (k + i)) fun x => by
    induction x using grade_induction n k with
    | gen M φ y =>
      apply Submodule.subset_span
      refine ⟨M, φ, M.sq i k y, ?_⟩
      funext w
      exact congrArg φ (word_append_singleton k n w i M y).symm
    | zero => exact Submodule.zero_mem _
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c _ hx => exact Submodule.smul_mem _ c hx

/-- The lift intertwines the squares of the source with right append on records. -/
theorem sq_lift (n : ℕ) (M : UnstableModule) (φ : M.grade n →ₗ[ZMod 2] ZMod 2)
    (i k : ℕ) (x : M.grade k) :
    sq n i k (lift n M φ k x) = lift n M φ (k + i) (M.sq i k x) := by
  apply Subtype.ext
  funext w
  exact congrArg φ (word_append_singleton k n w i M x)

end HigherToposTheory.WielandUnstableSquares.BrownGitler
