module

import HigherToposTheory.Chapter7.FiniteAlexandrovSheafShape

/-!
# Examples for sheaves on finite Alexandrov spaces (HTT Remark 7.1.0.2)

Concrete witnesses for `HigherToposTheory.Chapter7.FiniteAlexandrovSheafShape`:
* the hypotheses of the finite Alexandrov results are met by the four-point crown, whose
  topology is the upper Alexandrov topology by definition;
* the local system with the single moving edge `a ≤ c` lies in the class of the twisted normal form
  `norm true` (whose only moving edge is `b ≤ d`), while the two moving edges `a ≤ c` and `a ≤ d`
  cancel and give the class of the untwisted `norm false`. These two classes differ, so they give
  different path components of `Γ(P; Δ N(B C₂))`;
* no map from `[P, |N(B C₂)|]` onto these components exists.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.AlexandrovCrown
open HigherToposTheory.FiniteAlexandrovSheafShape

-- The crown's topology is its upper Alexandrov topology, and it is finite, so restriction of
-- sheaves on the crown to its four principal opens is a categorical equivalence onto
-- `Fun(N(P), 𝒮)`.
example : SSet.categoricalEquivalences
    (principalRestriction (Q := P) (fun _ ↦ Iff.rfl)) :=
  categoricalEquivalences_principalRestriction _

-- One moving edge `a ≤ c`: the class is the twisted one, that of `norm true`, whose only moving
-- edge is `b ≤ d`.
example : simplicialMapClass (nerveMap (system ⟨true, false, false, false⟩)) =
    simplicialMapClass (nerveMap (norm true)) :=
  simplicialMapClass_nerveMap _

-- Two moving edges `a ≤ c` and `a ≤ d` cancel: the class is the untwisted one, that of
-- `norm false`, and differs from the previous one.
example : simplicialMapClass (nerveMap (system ⟨true, true, false, false⟩)) =
      simplicialMapClass (nerveMap (norm false)) ∧
    simplicialMapClass (nerveMap (system ⟨true, true, false, false⟩)) ≠
      simplicialMapClass (nerveMap (system ⟨true, false, false, false⟩)) := by
  rw [simplicialMapClass_nerveMap (system ⟨true, true, false, false⟩),
    simplicialMapClass_nerveMap (system ⟨true, false, false, false⟩)]
  exact ⟨rfl, simplicialMapClass_norm_ne⟩

-- Under any identification of `π₀ Γ(P; Δ N(B C₂))` with the homotopy classes, the untwisted and
-- twisted systems give different components.
example (e : SSet.π₀ (spaces.vertexEquiv crownGlobalSections).obj ≃
      (simplicialMapClasses (nerve P)).obj (nerve B)) :
    e.symm (simplicialMapClass (nerveMap (norm false))) ≠
      e.symm (simplicialMapClass (nerveMap (norm true))) :=
  fun h ↦ simplicialMapClass_norm_ne (e.symm.injective h)

-- Every component is the untwisted or the twisted one.
example (e : SSet.π₀ (spaces.vertexEquiv crownGlobalSections).obj ≃
      (simplicialMapClasses (nerve P)).obj (nerve B))
    (x : SSet.π₀ (spaces.vertexEquiv crownGlobalSections).obj) :
    x = e.symm (simplicialMapClass (nerveMap (norm false))) ∨
      x = e.symm (simplicialMapClass (nerveMap (norm true))) := by
  rcases simplicialMapClass_eq_norm (e x) with h | h
  · exact .inl (by rw [← h, Equiv.symm_apply_apply])
  · exact .inr (by rw [← h, Equiv.symm_apply_apply])

-- The real line is a path-connected `T₁` target different from `|N(B C₂)|`; no map from the
-- homotopy classes `P ⟶ ℝ` onto `π₀ Γ(P; Δ N(B C₂))` exists either.
example (φ : Quot (@ContinuousMap.Homotopic P ℝ _ _) →
      SSet.π₀ (spaces.vertexEquiv crownGlobalSections).obj) :
    ¬ Function.Surjective φ :=
  not_surjective_crown_globalSections φ
