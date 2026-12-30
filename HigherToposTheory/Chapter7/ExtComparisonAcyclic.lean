module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.FiveLemma

/-!
# Comparing Ext groups using acyclic images of injectives

An exact additive functor need not preserve injective objects. A comparison
with a fixed coefficient in the target nevertheless induces isomorphisms on
Ext groups when the degree-zero comparison is bijective and images of source
injectives are acyclic for that coefficient. The map is induced by the actual
exact functor followed by precomposition with the given coefficient morphism.
The proof uses the stock covariant long exact Ext sequences and dimension
shifting, including the degree-zero-to-one step.

This is used for the change-of-scalars comparison towards HTT Counterexample
6.5.4.8, where forgetting scalars need not preserve injectives.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace HigherToposTheory.FlasqueCohomology

universe w w'

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {A : C} {B : D} (ι : B ⟶ F.obj A)

/-- The actual comparison map, induced by the exact functor and precomposition
with the chosen coefficient morphism. -/
def extComparison (Y : C) (n : ℕ) : Ext.{w} A Y n →+ Ext.{w'} B (F.obj Y) n :=
  ((Ext.mk₀ ι).precomp (F.obj Y) (zero_add n)).comp (F.mapExtAddHom A Y n)

@[simp] theorem extComparison_mk₀ {Y : C} (f : A ⟶ Y) :
    extComparison F ι Y 0 (Ext.mk₀ f) = Ext.mk₀ (ι ≫ F.map f) := by
  simp only [extComparison, AddMonoidHom.comp_apply, Functor.mapExtAddHom_apply]
  rw [Ext.mapExactFunctor_mk₀]
  exact Ext.mk₀_comp_mk₀ ι (F.map f)

/-- The comparison commutes with actual postcomposition by Ext classes. In
particular this gives naturality on maps and on the connecting maps of the
long exact sequences. -/
theorem extComparison_comp {Y Z : C} {n m k : ℕ} (e : Ext.{w} A Y n)
    (f : Ext.{w} Y Z m) (h : n + m = k) :
    extComparison F ι Z k (e.comp f h) =
      (extComparison F ι Y n e).comp (f.mapExactFunctor F) h := by
  simp only [extComparison, AddMonoidHom.comp_apply, Functor.mapExtAddHom_apply,
    Ext.mapExactFunctor_comp]
  exact (Ext.comp_assoc (Ext.mk₀ ι) (e.mapExactFunctor F) (f.mapExactFunctor F)
    (zero_add n) h (by simp [h])).symm

/-- A degree-zero isomorphism and acyclicity of images of injectives suffice
for the actual comparison of Ext groups in every degree. -/
theorem extComparison_bijective [EnoughInjectives C]
    (h₀ : ∀ Y : C, Function.Bijective (fun f : A ⟶ Y ↦ ι ≫ F.map f))
    (hI : ∀ I : C, Injective I → ∀ n : ℕ, Subsingleton (Ext.{w'} B (F.obj I) (n + 1)))
    (Y : C) (n : ℕ) : Function.Bijective (extComparison F ι Y n) := by
  induction n generalizing Y with
  | zero =>
    constructor
    · intro x y he
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective A Y).surjective x
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective A Y).surjective y
      rw [extComparison_mk₀, extComparison_mk₀] at he
      exact congrArg Ext.mk₀ ((h₀ Y).injective ((Ext.mk₀_bijective B (F.obj Y)).injective he))
    · intro x
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective B (F.obj Y)).surjective x
      obtain ⟨f, hf⟩ := (h₀ Y).surjective g
      exact ⟨Ext.mk₀ f, (extComparison_mk₀ F ι f).trans (congrArg Ext.mk₀ hf)⟩
  | succ n ih =>
    let I : InjectivePresentation Y := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    let hSF := hS.map_of_exact F
    let : Subsingleton (Ext.{w'} B (S.map F).X₂ (n + 1)) := hI I.J I.injective n
    let : Injective S.X₂ := I.injective
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (extComparison F ι S.X₂ n) (extComparison F ι S.X₃ n)
      (extComparison F ι S.X₁ (n + 1))
      (by
        ext e
        change (extComparison F ι S.X₂ n e).comp (Ext.mk₀ (F.map S.g)) (add_zero n) =
          extComparison F ι S.X₃ n (e.comp (Ext.mk₀ S.g) (add_zero n))
        rw [extComparison_comp, Ext.mapExactFunctor_mk₀])
      (by
        ext e
        change (extComparison F ι S.X₃ n e).comp hSF.extClass rfl =
          extComparison F ι S.X₁ (n + 1) (e.comp hS.extClass rfl)
        rw [extComparison_comp, Ext.mapExactFunctor_extClass])
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' A hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' B hSF n (n + 1) rfl))
      (ih _).surjective (ih _)
      (fun x₁ ↦ Ext.covariant_sequence_exact₁ _ hS x₁ (Ext.eq_zero_of_injective _) rfl)
      (fun y₁ ↦ Ext.covariant_sequence_exact₁ _ hSF y₁ (Subsingleton.elim _ _) rfl)

end HigherToposTheory.FlasqueCohomology
