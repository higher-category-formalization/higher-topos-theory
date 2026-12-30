module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# Nested cokernels and relative homology

The last three terms of Mathlib's kernel-cokernel sequence form a short exact sequence
when the second map is monic. For chain complexes of modules this gives vanishing
of the outer relative homology when the inner classes generate the full relative homology.
-/

public section

open CategoryTheory Category Limits HomologicalComplex

universe u v w

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C] [Abelian C] {A B D : C}

/-- The canonical sequence `coker i ⟶ coker (i ≫ j) ⟶ coker j`. -/
noncomputable abbrev cokernelTriple (i : A ⟶ B) (j : B ⟶ D) : ShortComplex C :=
  (kernelCokernelCompSequence.snakeInput i j).L₃

/-- The canonical sequence of nested cokernels is short exact when `j` is monic. -/
theorem cokernelTriple_shortExact (i : A ⟶ B) (j : B ⟶ D) [Mono j] :
    (cokernelTriple i j).ShortExact where
  exact := (kernelCokernelCompSequence.snakeInput i j).L₃_exact
  mono_f := (kernelCokernelCompSequence.snakeInput i j).L₂'_exact.mono_g
    ((isZero_kernel_of_mono j).eq_zero_of_src _)
  epi_g := inferInstanceAs (Epi ((kernelCokernelCompSequence i j).map' 4 5))

/-- If inner classes span the full relative homology after an injective comparison, and
the preceding inner homology is zero, the outer relative homology in degree `n` vanishes.
In degree zero the preceding-degree hypothesis is vacuous. -/
theorem isZero_homology_of_shortExact_of_span {R : Type u} [Ring R]
    {S : ShortComplex (ChainComplex (ModuleCat.{v} R) ℕ)} (hS : S.ShortExact) (n : ℕ)
    {H : ModuleCat.{v} R} (p : S.X₂.homology n ⟶ H) [Mono p] {J : Type w}
    (classes : J → S.X₁.homology n)
    (hspan : Submodule.span R (Set.range (fun a ↦ p (homologyMap S.f n (classes a)))) = ⊤)
    (hInner : ∀ k, k + 1 = n → IsZero (S.X₁.homology k)) : IsZero (S.X₃.homology n) := by
  let f := homologyMap S.f n
  have hle : Submodule.span R (Set.range (fun a ↦ p (f (classes a)))) ≤
      LinearMap.range (f ≫ p).hom := by
    apply Submodule.span_le.2
    rintro _ ⟨a, rfl⟩
    exact ⟨classes a, rfl⟩
  have hs : Function.Surjective (f ≫ p).hom :=
    LinearMap.range_eq_top.1 (top_unique (hspan ▸ hle))
  have hf : Epi f := (ModuleCat.epi_iff_surjective _).2 fun x ↦ by
    obtain ⟨y, hy⟩ := hs (p x)
    exact ⟨y, (ModuleCat.mono_iff_injective p).1 inferInstance hy⟩
  rw [← exactAt_iff_isZero_homology]
  refine hS.exactAt_X₃ n hf fun k hk ↦ ?_
  exact ⟨fun _ _ _ ↦ (hInner k hk).eq_of_tgt _ _⟩

end HigherToposTheory
