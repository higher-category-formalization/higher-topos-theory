module

import HigherToposTheory.Chapter7.AlexandrovCrownMonodromy
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Paracompact

/-!
# Examples for the four-point Alexandrov crown (HTT Remark 7.1.0.2)

Concrete witnesses for `HigherToposTheory.Chapter7.AlexandrovCrownMonodromy`:
* moving (nonidentity) edge assignments and XOR cancellation in square monodromy;
* failure of surjectivity from `Quot (@ContinuousMap.Homotopic P ℝ _ _)` (a non-singleton
  path-connected Hausdorff target) onto `SSet.π₀ (nerve (P ⥤ B))`;
* distinction between Lurie's Hausdorff paracompactness (`¬ T1Space P`) and Mathlib's
  separation-free `ParacompactSpace P`;
* explicit overlap sign-flip obstruction preventing local sections of `norm true` on `Ici a` and
  `Ici b` from agreeing on `{c, d}`, contrasted with unique gluing of the two constant global
  sections of `norm false`.
-/

open Set CategoryTheory HigherToposTheory.AlexandrovCrown

-- A functor with a single moving (nonidentity) edge `a ≤ c` has monodromy `true`, is naturally
-- isomorphic to `norm true`, and lies in a different `π₀`-component from `norm false`.
example :
    let F := system ⟨true, false, false, false⟩
    parity (edges F) = true ∧
    Nonempty (F ≅ norm true) ∧
    component F ≠ component (norm false) := by
  refine ⟨rfl, (iso_iff _ _).2 rfl, fun h ↦ ?_⟩
  have := congrArg components h
  change true = false at this
  exact Bool.noConfusion this

-- Two moving edges (`a ≤ c` and `b ≤ c`) cancel in the square monodromy XOR, so the functor is
-- naturally isomorphic to `norm false` and defines the same component in `SSet.π₀ (nerve (P ⥤ B))`.
example :
    let G := system ⟨true, false, true, false⟩
    parity (edges G) = false ∧
    Nonempty (G ≅ norm false) ∧
    component G = component (norm false) := by
  refine ⟨rfl, (iso_iff _ _).2 rfl, ?_⟩
  apply components.injective
  rfl

-- Non-singleton path-connected Hausdorff target `ℝ`: every continuous map `P → ℝ` is constant and
-- no map from `[P, ℝ]` to `SSet.π₀ (nerve (P ⥤ B))` is surjective.
example (f : C(P, ℝ)) : f P.b = f P.a ∧ f P.c = f P.a ∧ f P.d = f P.a :=
  ⟨every_map_constant f.continuous P.b,
   every_map_constant f.continuous P.c,
   every_map_constant f.continuous P.d⟩

example (φ : Quot (@ContinuousMap.Homotopic P ℝ _ _) → SSet.π₀ (nerve (P ⥤ B))) :
    ¬ Function.Surjective φ :=
  comparison_not_surjective φ

-- `P` fails `T₁` (hence fails Lurie's paracompact-Hausdorff convention), yet satisfies Mathlib's
-- separation-free `ParacompactSpace` axiom because `P` is finite (hence compact).
example : ¬ T1Space P ∧ ParacompactSpace P := by
  refine ⟨not_T1, ?_⟩
  have : Finite P := Finite.of_equiv (Fin 4)
    { toFun := fun i ↦ match i with | 0 => P.a | 1 => P.b | 2 => P.c | 3 => P.d
      invFun := fun x ↦ match x with | P.a => 0 | P.b => 1 | P.c => 2 | P.d => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  infer_instance

-- Over the two principal charts `Ici a` and `Ici b`, `norm true` admits two distinct local
-- sections on each chart, yet any pair of local sections that agree at `c` must disagree at `d`,
-- witnessing the gluing obstruction behind `twisted_no_global`.
example (sA : Sections (norm true) (Ici P.a)) (sB : Sections (norm true) (Ici P.b))
    (hc : sA.atPoint ⟨P.c, (trivial : P.a ≤ P.c)⟩ = sB.atPoint ⟨P.c, (trivial : P.b ≤ P.c)⟩) :
    sA.atPoint ⟨P.d, (trivial : P.a ≤ P.d)⟩ ≠ sB.atPoint ⟨P.d, (trivial : P.b ≤ P.d)⟩ := by
  have hac : sA.atPoint ⟨P.c, (trivial : P.a ≤ P.c)⟩ =
      (sA.atPoint ⟨P.a, le_refl P.a⟩ ^^ false) :=
    sA.along (x := P.a) (y := P.c) (le_refl P.a) trivial (edge P.a P.c trivial)
  have had : sA.atPoint ⟨P.d, (trivial : P.a ≤ P.d)⟩ =
      (sA.atPoint ⟨P.a, le_refl P.a⟩ ^^ false) :=
    sA.along (x := P.a) (y := P.d) (le_refl P.a) trivial (edge P.a P.d trivial)
  have hbc : sB.atPoint ⟨P.c, (trivial : P.b ≤ P.c)⟩ =
      (sB.atPoint ⟨P.b, le_refl P.b⟩ ^^ false) :=
    sB.along (x := P.b) (y := P.c) (le_refl P.b) trivial (edge P.b P.c trivial)
  have hbd : sB.atPoint ⟨P.d, (trivial : P.b ≤ P.d)⟩ =
      (sB.atPoint ⟨P.b, le_refl P.b⟩ ^^ true) :=
    sB.along (x := P.b) (y := P.d) (le_refl P.b) trivial (edge P.b P.d trivial)
  simp only [Bool.xor_false] at hac had hbc
  rw [had, hbd, ← hac, hc, hbc]
  cases sB.atPoint ⟨P.b, le_refl P.b⟩ <;> decide

-- By contrast, `norm false` admits two distinct constant global sections, and `unique_gluing`
-- recovers `untwisted_global true` uniquely from its restrictions to `{Ici a, Ici b}`.
example :
    untwisted_global false ≠ untwisted_global true ∧
    (∃! t : Sections (norm false) (⋃ i : Bool, if i then Ici P.a else Ici P.b),
      ∀ i : Bool, restrict (subset_iUnion _ i) t =
        restrict (subset_univ _) (untwisted_global true)) := by
  refine ⟨fun h ↦ Bool.false_ne_true (congrArg (fun s ↦ s.atPoint ⟨P.a, trivial⟩) h), ?_⟩
  refine unique_gluing (F := norm false) (U := fun i : Bool ↦ if i then Ici P.a else Ici P.b)
    (fun i ↦ by cases i <;> exact (principal_minimal _).1)
    (fun _ ↦ restrict (subset_univ _) (untwisted_global true))
    (fun _ _ _ _ _ ↦ rfl)
