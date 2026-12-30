module

public import HigherToposTheory.Chapter1.JoyalStrongWeakEquivalenceComplete
public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications

/-!
# Examples for HTT Remark 1.1.5.15: Joyal's strong vs. weak categorical equivalences

Positive witnesses, quasicategory agreement, and negative controls exercising the exported
theorems of `HigherToposTheory.Chapter1.JoyalStrongWeakEquivalenceComplete`:

* **Non-identity, non-isomorphism positive witnesses**: both `coherentIso.sourceInclusion : Δ[0] ⟶ J`
  and `stdSimplex.isTerminalObj₀.from (nerve (Codiscrete (ULift Bool))) : N(Codiscrete Bool) ⟶ Δ[0]`
  are maps between distinct quasicategories that are `JoyalTerminology.strong` (and hence
  `SimplicialMap.IsCategoricalEquivalence` and Joyal model weak equivalences) yet are NOT
  simplicial isomorphisms (`¬ IsIso`).
* **Isomorphism positive witness**: `(stdSimplex.isoNerve 2).hom : Δ[2] ⟶ N(Fin 3)` is a strong
  categorical equivalence and an HTT Definition 1.1.5.14 categorical equivalence.
* **Strict separation (negative controls for strong equivalence)**:
  - The inner triangle horn `Λ[2, 1] ↪ Δ[2]` is a `SimplicialMap.IsCategoricalEquivalence`
    (HTT Definition 1.1.5.14), yet fails `JoyalTerminology.strong`, fails both right-invertibility
    on `Δ[2]` and left-invertibility on `Λ[2, 1]`, and fails surjectivity of restriction into
    `Λ[2, 1]` itself.
  - The inner tetrahedral horn `Λ[3, 2] ↪ Δ[3]` witnesses the same separation in dimension 3.
* **Negative control for both notions**: `Δ[1] ⟶ Δ[0]` is a weak homotopy equivalence
  (`simplicialGeometricWeakEquivalences_stdSimplex`), yet fails both HTT Definition 1.1.5.14
  categorical equivalence and Joyal strong categorical equivalence.
-/

@[expose] public section

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.JoyalTerminology
open scoped Simplicial

universe u

namespace HigherToposTheory.JoyalStrongWeakEquivalenceExamples

/-! ### Non-isomorphism positive witnesses between quasicategories -/

/-- The source inclusion `Δ[0] ⟶ coherentIso` is a Joyal strong categorical equivalence, an HTT
Definition 1.1.5.14 categorical equivalence, and a weak equivalence in the Joyal model structure,
while failing to be an isomorphism of simplicial sets. -/
theorem coherentIso_sourceInclusion_strong_and_not_isIso :
    strong coherentIso.sourceInclusion.{u} ∧
      SimplicialMap.IsCategoricalEquivalence coherentIso.sourceInclusion.{u} ∧
      (letI := joyalModelCategory.{u};
        HomotopicalAlgebra.weakEquivalences SSet.{u} coherentIso.sourceInclusion.{u}) ∧
      ¬ IsIso coherentIso.sourceInclusion.{u} := by
  have hStrong : strong coherentIso.sourceInclusion.{u} :=
    (strong_iff_weak_on_quasicategories coherentIso.sourceInclusion.{u}).2
      coherentIso.categoricalEquivalence_sourceInclusion
  refine ⟨hStrong, isCategoricalEquivalence_of_strong hStrong,
    joyalWeakEquivalence_of_strong hStrong, ?_⟩
  intro hIso
  have hBij : Function.Bijective (coherentIso.sourceInclusion.{u}.app (op ⦋0⦌)) :=
    (isIso_iff_bijective _).1
      (inferInstanceAs (IsIso (coherentIso.sourceInclusion.{u}.app (op ⦋0⦌))))
  obtain ⟨x, hx⟩ := hBij.2 coherentIso.x₀
  obtain ⟨y, hy⟩ := hBij.2 coherentIso.x₁
  have hxy : x = y := by
    apply SSet.yonedaEquiv.symm.injective
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hxy] at hx
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) (hx.symm.trans hy))

/-- The projection `N(Codiscrete (ULift Bool)) ⟶ Δ[0]` is a non-isomorphism map between distinct
quasicategories that is a categorical equivalence (HTT Definition 1.1.5.14) and therefore a Joyal
strong categorical equivalence via `strong_iff_isCategoricalEquivalence_of_quasicategories`. -/
theorem codiscreteBool_toPoint_strong_and_not_isIso :
    let p := stdSimplex.isTerminalObj₀.from (nerve (Codiscrete (ULift.{u} Bool)))
    strong p ∧ SimplicialMap.IsCategoricalEquivalence p ∧ ¬ IsIso p := by
  intro p
  have hCat : SimplicialMap.IsCategoricalEquivalence p :=
    (isCategoricalEquivalence_nerve_of_unique (Codiscrete.mk (ULift.up.{u} true))).1
  refine ⟨(strong_iff_isCategoricalEquivalence_of_quasicategories p).2 hCat, hCat, ?_⟩
  intro hIso
  have hInj : Function.Injective (p.app (op ⦋0⦌)) :=
    ((isIso_iff_bijective _).1 (inferInstanceAs (IsIso (p.app (op ⦋0⦌))))).1
  have hEq : nerveEquiv.symm (Codiscrete.mk (ULift.up.{u} true)) =
      nerveEquiv.symm (Codiscrete.mk (ULift.up.{u} false)) :=
    hInj (by
      apply SSet.yonedaEquiv.symm.injective
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hBool := congrArg (fun x ↦ (nerveEquiv x).as.down) hEq
  simp at hBool

/-- The standard simplex / poset-nerve isomorphism `Δ[2] ⟶ N(Fin 3)` is both strong and an HTT
Definition 1.1.5.14 categorical equivalence. -/
theorem stdSimplex_isoNerve_strong_and_categorical :
    strong (stdSimplex.isoNerve.{u} 2).hom ∧
      SimplicialMap.IsCategoricalEquivalence (stdSimplex.isoNerve.{u} 2).hom :=
  let h := strong_of_iso (stdSimplex.isoNerve.{u} 2)
  ⟨h, isCategoricalEquivalence_of_strong h⟩

/-! ### Strict separation: inner horn inclusions -/

/-- The inner triangle horn `Λ[2, 1] ↪ Δ[2]` is a categorical equivalence in the sense of HTT
Definition 1.1.5.14, fails `JoyalTerminology.strong`, admits neither a right nor a left inverse up
to `SameClass`, and fails surjectivity of restriction into `Λ[2, 1]` itself. -/
theorem inner_triangle_separation :
    SimplicialMap.IsCategoricalEquivalence (horn.{u} 2 1).ι ∧
      ¬ strong (horn.{u} 2 1).ι ∧
      (¬ ∃ r, SameClass (r ≫ (horn.{u} 2 1).ι) (𝟙 (Δ[2] : SSet.{u}))) ∧
      (¬ ∃ r, SameClass ((horn.{u} 2 1).ι ≫ r) (𝟙 (horn.{u} 2 1 : SSet.{u}))) ∧
      ¬ Function.Surjective (restrict (horn.{u} 2 1).ι (horn.{u} 2 1 : SSet.{u})) :=
  isCategoricalEquivalence_and_bothSidesObstruction_innerHorn 0 1 (by decide) (by decide)

/-- The inner tetrahedral horn `Λ[3, 2] ↪ Δ[3]` separates HTT Definition 1.1.5.14 categorical
equivalence from Joyal's strong categorical equivalence in dimension 3. -/
theorem inner_tetrahedron_separation :
    SimplicialMap.IsCategoricalEquivalence (horn.{u} 3 2).ι ∧
      ¬ strong (horn.{u} 3 2).ι ∧
      ¬ Function.Surjective (restrict (horn.{u} 3 2).ι (horn.{u} 3 2 : SSet.{u})) := by
  have h := isCategoricalEquivalence_and_bothSidesObstruction_innerHorn.{u} 1 2
    (by decide) (by decide)
  exact ⟨h.1, h.2.1, h.2.2.2.2⟩

/-! ### Negative control: `Δ[1] ⟶ Δ[0]` is a weak homotopy equivalence failing both notions -/

/-- The projection `Δ[1] ⟶ Δ[0]` is a weak homotopy equivalence
(`simplicialGeometricWeakEquivalences_stdSimplex`), yet fails both HTT Definition 1.1.5.14
categorical equivalence and Joyal's strong categorical equivalence. -/
theorem stdSimplex_one_toPoint_not_categorical_and_not_strong :
    simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ∧
      ¬ SimplicialMap.IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ∧
      ¬ strong (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
  ⟨simplicialGeometricWeakEquivalences_stdSimplex _,
    SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint,
    fun h ↦ SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint
      (isCategoricalEquivalence_of_strong h)⟩

end HigherToposTheory.JoyalStrongWeakEquivalenceExamples
