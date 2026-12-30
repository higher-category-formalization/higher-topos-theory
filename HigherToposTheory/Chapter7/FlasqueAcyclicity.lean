module

public import HigherToposTheory.Chapter7.FlasqueInjectives
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# Flasque acyclicity for ordinary sheaves

Every flasque sheaf of abelian groups is acyclic for the actual global-section
cohomology `CategoryTheory.Sheaf.H`. The proof uses the injective embedding of
an arbitrary flasque sheaf and the resulting short exact sequence. The
vanishing of degree one follows by lifting global sections of the cokernel;
higher degrees follow by dimension shifting, since the cokernel is flasque.

This is an ordinary cohomology prerequisite for HTT Counterexample 6.5.4.8.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopCat TopologicalSpace Opposite

universe u

namespace HigherToposTheory.FlasqueCohomology

variable {X : TopCat.{u}}

/-- All positive-degree cohomology groups of a flasque sheaf of abelian groups vanish. -/
theorem abelianFlasque_acyclic
    (F : X.Sheaf AddCommGrpCat.{u}) [TopCat.Sheaf.IsFlasque F] (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H F (n + 1)) := by
  induction n generalizing F with
  | zero =>
    let S := ShortComplex.mk (Injective.ι F) _ (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel S.f }
    let : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    let : TopCat.Sheaf.IsFlasque S.X₁ := inferInstanceAs (TopCat.Sheaf.IsFlasque F)
    apply subsingleton_of_forall_eq 0
    intro a
    have ha : CategoryTheory.Sheaf.H.map S.f 1 a = 0 := Subsingleton.elim _ _
    obtain ⟨b, hb⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS a ha (n₀ := 0) rfl
    -- Flasqueness of the kernel gives surjectivity on the actual global sections.
    have epiG : Epi (S.g.hom.app (op (⊤ : Opens X))) :=
      TopCat.Sheaf.IsFlasque.epi_of_shortExact hS
    let terminal : IsTerminal (⊤ : Opens X) := Limits.isTerminalTop
    obtain ⟨s, hs⟩ := (AddCommGrpCat.epi_iff_surjective _).mp epiG
      (CategoryTheory.Sheaf.H.equiv₀ S.X₃ terminal b)
    let a₀ := (CategoryTheory.Sheaf.H.equiv₀ S.X₂ terminal).symm s
    -- Transfer that lift through the stock degree-zero evaluation equivalence.
    have hab : CategoryTheory.Sheaf.H.map S.g 0 a₀ = b := by
      apply (CategoryTheory.Sheaf.H.equiv₀ S.X₃ terminal).injective
      rw [← CategoryTheory.Sheaf.H.equiv₀_naturality]
      simpa [a₀] using hs
    rw [← hb, ← hab]
    exact Function.Exact.apply_apply_eq_zero
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (CategoryTheory.Sheaf.H.longSequence_exact₃' hS 0 1 rfl)) a₀
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι F) _ (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel S.f }
    let : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    let : TopCat.Sheaf.IsFlasque S.X₁ := inferInstanceAs (TopCat.Sheaf.IsFlasque F)
    let : TopCat.Sheaf.IsFlasque S.X₂ := abelianInjective_isFlasque _
    -- The cokernel of this embedding is again flasque.
    let : TopCat.Sheaf.IsFlasque S.X₃ := TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS
    have : Subsingleton (CategoryTheory.Sheaf.H S.X₃ (n + 1)) := ih S.X₃
    apply subsingleton_of_forall_eq 0
    intro a
    have ha : CategoryTheory.Sheaf.H.map S.f (n + 1 + 1) a = 0 := Subsingleton.elim _ _
    obtain ⟨b, hb⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS a ha (n₀ := n + 1) rfl
    rw [← hb, show b = 0 from Subsingleton.elim _ _, map_zero]

end HigherToposTheory.FlasqueCohomology
