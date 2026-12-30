module

public import HigherToposTheory.Chapter7.OrderComparisonProjection

/-!
# Binder geometry for pure-order bounded formulas (HTT Example 7.2.4.21, prerequisite)

Bounded order-formula induction uses an environment sending free or bound variables to ambient
coordinates or named parameters. `Fin.snoc` appends a newly bound variable last; `Option.none`
supplies the projected coordinate and `Option.some` preserves existing variables. These evaluation
identities and closure lemmas for equality, weak order, implication, and universal quantification
are independent of syntax.

Source: Lurie, *Higher Topos Theory* (IAS April 2017), Example 7.2.4.21, printed p. 748 /
PDF p. 766. Source handoff: Hub #3760.
-/

@[expose] public section

open Set HigherToposTheory.OrderComparisonFrontiers HigherToposTheory.OrderComparisonProjection

namespace HigherToposTheory.OrderFormulaBinders

universe u v w
variable {I : Type u} {M : Type v} {α : Type w} {n : ℕ}

abbrev Env (I : Type u) (M : Type v) (α : Type w) (n : ℕ) := α ⊕ Fin n → Term I M

def weaken : Term I M → Term (Option I) M
  | .inl i => .inl (some i)
  | .inr a => .inr a

theorem val_weaken (q : Term I M) (x : I → M) (z : M) :
    valAt (weaken q) (extend x z) = valAt q x := by
  cases q <;> rfl

def step (σ : Env I M α n) : Env (Option I) M α (n + 1) :=
  Sum.elim (fun a ↦ weaken (σ (.inl a)))
    (Fin.lastCases (.inl none) (fun j ↦ weaken (σ (.inr j))))

def freeVals (σ : Env I M α n) (x : I → M) : α → M := fun a ↦ valAt (σ (.inl a)) x

def boundVals (σ : Env I M α n) (x : I → M) : Fin n → M := fun j ↦ valAt (σ (.inr j)) x

theorem free_step (σ : Env I M α n) (x : I → M) (z : M) :
    freeVals (step σ) (extend x z) = freeVals σ x := by
  funext a
  exact val_weaken _ x z

theorem bound_step (σ : Env I M α n) (x : I → M) (z : M) :
    boundVals (step σ) (extend x z) = Fin.snoc (boundVals σ x) z := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [boundVals, step, Fin.lastCases_last, valAt, extend, Option.elim']
  | cast j => simpa [boundVals, step] using val_weaken (σ (.inr j)) x z

theorem env_val (σ : Env I M α n) (x : I → M) (i : α ⊕ Fin n) :
    Sum.elim (freeVals σ x) (boundVals σ x) i = valAt (σ i) x := by
  cases i <;> rfl

variable [LinearOrder M]

theorem cutEq (a b : Term I M) : OrderCut I M {x | valAt a x = valAt b x} := by
  have h := ((OrderCut.atom a b).union (.atom b a)).compl
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_compl_iff, mem_union, cut]
  exact ⟨fun e ↦ by rw [e]; simp, fun e ↦ le_antisymm
    (le_of_not_gt (fun z ↦ e (Or.inr z)))
    (le_of_not_gt (fun z ↦ e (Or.inl z)))⟩

theorem cutLE (a b : Term I M) : OrderCut I M {x | valAt a x ≤ valAt b x} := by
  convert (OrderCut.atom b a).compl using 1
  ext x
  exact not_lt.symm

theorem cutImp {s t : Set (I → M)} (p : OrderCut I M s) (q : OrderCut I M t) :
    OrderCut I M {x | x ∈ s → x ∈ t} := by
  classical
  convert p.compl.union q using 1
  ext x
  exact imp_iff_not_or

theorem cutAll (gap : GapRealization M) (σ : Env I M α n)
    (p : (α → M) → (Fin (n + 1) → M) → Prop)
    (hp : OrderCut (Option I) M {y | p (freeVals (step σ) y) (boundVals (step σ) y)}) :
    OrderCut I M {x | ∀ z : M, p (freeVals σ x) (Fin.snoc (boundVals σ x) z)} := by
  have h := (orderCut_project_of_gap gap hp.compl).compl
  convert h using 1
  ext x
  change (∀ z, p _ _) ↔
    ¬ ∃ z, ¬ p (freeVals (step σ) (extend x z)) (boundVals (step σ) (extend x z))
  simp only [free_step, bound_step, not_exists, not_not]

end HigherToposTheory.OrderFormulaBinders
