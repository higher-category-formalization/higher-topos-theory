module

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.HypercompletionExistence
import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace

/-!
# The hypercompletion of a non-hypercomplete ∞-topos

1. Let `X` be an ∞-topos. Composition with the inclusion of the hypercompletion `X^` is an
   isomorphism `Fun_*(X, X^) ≅ Fun_*(X, X)` only if `X` is hypercomplete, because the identity of
   `X` has to factor through `X^`. So the hypothesis on `Y` in HTT Proposition 6.5.2.13 cannot be
   omitted.
2. Let `X` be the ∞-topos of sheaves of spaces on the infinite pseudosphere. It is not
   hypercomplete, so 1 applies: `Fun_*(X, X^) ⟶ Fun_*(X, X)` is not an isomorphism, although
   `Fun_*(X^, X^) ⟶ Fun_*(X^, X)` is one.
3. Some sheaf `F` on the infinite pseudosphere has an `∞`-connective morphism to a hypercomplete
   sheaf which is not an equivalence. So the class of `∞`-connective morphisms, which is of small
   generation, is larger than the class of equivalences.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheoryExamples.HypercompletionExistence

noncomputable section

universe u

/-- For `Y = X` the hypothesis in HTT Proposition 6.5.2.13 that `Y` is hypercomplete is
necessary. -/
theorem isIso_geometricFunctorsHypercompletionInclusion_self_iff {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) :
    IsIso (hX.geometricFunctorsHypercompletionInclusion X) ↔ hypercompletion X = ⊤ := by
  refine ⟨fun h ↦ le_antisymm le_top ?_,
    hX.isIso_geometricFunctorsHypercompletionInclusion hX⟩
  -- The identity of `X` is a geometric morphism.
  let a : (geometricFunctors X X : SSet.{u + 1}) _⦋0⦌ := ⟨functionSpaceVertexEquiv X X (𝟙 _),
    (functionSpaceVertexEquiv_mem_geometricFunctors_iff _).2
      ⟨𝟙 _, isQuasicategoryLeftAdjoint_of_iso (Iso.refl _), isLeftExact_of_isIso _⟩⟩
  let Φ := hX.geometricFunctorsHypercompletionInclusion X
  let b := (inv Φ).app (op ⦋0⦌) a
  obtain ⟨G, hG⟩ := (functionSpaceVertexEquiv X (hypercompletion X : SSet.{u + 1})).surjective b.1
  have h₁ : Φ.app (op ⦋0⦌) b = a :=
    ConcreteCategory.congr_hom (congr_app (IsIso.inv_hom_id Φ) (op ⦋0⦌)) a
  have h₂ : functionSpaceVertexEquiv X X (G ≫ hypercompletionInclusion X) =
      functionSpaceVertexEquiv X X (𝟙 _) := by
    refine (functionSpaceVertexEquiv_post G (hypercompletionInclusion X)).symm.trans ?_
    rw [hG]
    refine Eq.trans ?_ (congrArg Subtype.val h₁)
    exact (ConcreteCategory.congr_hom
      (congr_app (hX.geometricFunctorsHypercompletionInclusion_ι X) (op ⦋0⦌)) b).symm
  have h₃ := (functionSpaceVertexEquiv X X).injective h₂
  intro d z _
  exact (congrArg (· ∈ (hypercompletion X).obj d)
    (ConcreteCategory.congr_hom (congr_app h₃ d) z)).mp (G.app d z).2

/-! ### The infinite pseudosphere -/

private abbrev Shv : SSet.{1} :=
  (sheavesOfSpace (ULift.{1} (ULift.{0} PseudoSphere)) spaces.{0} : SSet.{1})

private local instance : Shv.Quasicategory := fullSubcategory_quasicategory _

private theorem isInfinityTopos_shv : IsInfinityTopos.{0, 1} Shv := isInfinityTopos_sheavesOfSpace _

-- The hypercompletion of `Shv` has the same geometric morphisms from `Shv^` as `Shv`, but not the
-- same geometric morphisms from `Shv`.
example : IsIso (isInfinityTopos_shv.geometricFunctorsHypercompletionInclusion
      (hypercompletion Shv : SSet.{1})) ∧
    ¬ IsIso (isInfinityTopos_shv.geometricFunctorsHypercompletionInclusion Shv) :=
  ⟨isInfinityTopos_shv.isIso_geometricFunctorsHypercompletionInclusion
      isInfinityTopos_shv.isInfinityTopos_hypercompletion
      isInfinityTopos_shv.hypercompletion_hypercompletion_eq_top,
    fun h ↦ hypercompletion_sheavesOfSpace_pseudoSphere_ne_top.{0}
      ((isIso_geometricFunctorsHypercompletionInclusion_self_iff isInfinityTopos_shv).1 h)⟩

-- Some `∞`-connective morphism to a hypercomplete sheaf is not an equivalence.
example : ∃ (F G : Shv _⦋0⦌) (e : Edge F G), IsNConnective ⊤ e ∧
    G ∈ (hypercompletion Shv).obj (op ⦋0⦌) ∧ ¬ IsIso (homMk e) := by
  by_contra! h
  refine hypercompletion_sheavesOfSpace_pseudoSphere_ne_top.{0} (le_antisymm le_top ?_)
  intro d z _ v
  obtain ⟨G, e, he, hG⟩ :=
    isInfinityTopos_shv.exists_isNConnective_top_mem_hypercompletion (Shv.map v.op z)
  have := h _ G e he hG
  exact (mem_fullSubcategory_obj_zero _ _).1 (mem_hypercompletion_of_iso (asIso (homMk e)).symm hG)

end

end HigherToposTheoryExamples.HypercompletionExistence
