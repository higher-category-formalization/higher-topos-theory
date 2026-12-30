module

import HigherToposTheory.Chapter6.HypercompletionLocalization
import HigherToposTheory.Chapter7.NonHypercompleteCoherentSpace
import all Examples.CotopologicalLocalizations

/-!
# Examples for the hypercompletion of an ∞-topos (HTT §6.5.2)

1. Let `X` be the coherent space of HTT Counterexample 6.5.4.5. The ∞-topos `Shv(X)` is not
   hypercomplete. The skyscraper sheaves of spaces are hypercomplete, so some sheaf of spaces is
   not equal to any skyscraper sheaf.
2. A left exact localization of `Shv(X)` onto the hypercomplete objects is not an isomorphism, but
   it has the same points as `Shv(X)`. The inclusion induces an isomorphism on geometric morphisms
   from spaces, but not on geometric morphisms from `Shv(X)`. The existence of such a localization
   is a hypothesis.
3. The ∞-topos of spaces is hypercomplete, and the hypotheses on the localization functor hold.
4. The final objects of the ∞-category of spaces form an ∞-topos, as an accessible left exact
   localization of `spaces`. It does not contain the discrete spaces and is not cotopological.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheoryExamples.HypercompletionLocalization

noncomputable section

/-! ### The coherent space -/

private abbrev Shv : SSet.{1} :=
  (sheavesOfSpace (ULift.{1} ThreePointSpace.Sequences.{0}) spaces.{0} : SSet.{1})

private local instance : Shv.Quasicategory := fullSubcategory_quasicategory _

private theorem isInfinityTopos_shv : IsInfinityTopos.{0, 1} Shv :=
  isInfinityTopos_sheavesOfSpace (ULift.{1} ThreePointSpace.Sequences.{0})

/-- The skyscraper sheaf at `x` with stalk `K`. -/
private abbrev skyscraper (x : ULift.{1} ThreePointSpace.Sequences.{0}) (K : spaces.{0} _⦋0⦌) :
    Shv _⦋0⦌ := (pointOfSpace x).pushforward.app (op ⦋0⦌) K

/-- Skyscraper sheaves of spaces are hypercomplete, because stalks invert the `∞`-connective
morphisms. -/
private theorem skyscraper_mem (x : ULift.{1} ThreePointSpace.Sequences.{0}) (K : spaces.{0} _⦋0⦌) :
    skyscraper x K ∈ (hypercompletion Shv).obj (op ⦋0⦌) :=
  (pointOfSpace x).adjunction.forall_mem_hypercompletion_iff.2
    (fun _ _ _ hs ↦ hs.isIso_map_inverseImage (pointOfSpace x)) K

-- Not every sheaf of spaces on `X` is a skyscraper sheaf.
example : ∃ F : Shv _⦋0⦌, ∀ x K, skyscraper x K ≠ F := by
  by_contra! h
  refine hypercompletion_sheavesOfSpace_sequences_ne_top.{0} (le_antisymm le_top ?_)
  intro d z _ v
  obtain ⟨x, K, hK⟩ := h (Shv.map v.op z)
  exact (mem_fullSubcategory_obj_zero _ _).1 (hK ▸ skyscraper_mem x K)

-- The hypercompletion has the same points as `Shv(X)`, but not the same geometric morphisms from
-- `Shv(X)`: the identity of `Shv(X)` does not factor through the hypercompletion.
example {L : Shv ⟶ (fullSubcategory Shv (hypercompleteObjects Shv) : SSet.{1})}
    (hL : IsAccessibleLeftExactLocalization (hypercompleteObjects Shv) L) :
    IsIso (geometricFunctorsHypercompletionMap hL spaces.{0}) ∧
      ¬ IsIso (geometricFunctorsHypercompletionMap hL Shv) := by
  refine ⟨isIso_geometricFunctorsHypercompletionMap hL isInfinityTopos_shv isInfinityTopos_spaces
    (hypercompletion_eq_top_iff.2 fun _ hf ↦ IsNConnective.isIso_homMk_spaces hf), fun h ↦ ?_⟩
  refine hypercompletion_sheavesOfSpace_sequences_ne_top.{0} (le_antisymm le_top ?_)
  let a : (geometricFunctors Shv Shv : SSet.{1}) _⦋0⦌ := ⟨functionSpaceVertexEquiv Shv Shv (𝟙 _),
    (functionSpaceVertexEquiv_mem_geometricFunctors_iff _).2
      ⟨𝟙 _, isQuasicategoryLeftAdjoint_of_iso (Iso.refl _), isLeftExact_of_isIso _⟩⟩
  let Φ := geometricFunctorsHypercompletionMap hL Shv
  let b := (inv Φ).app (op ⦋0⦌) a
  obtain ⟨G, hG⟩ := (functionSpaceVertexEquiv Shv (hypercompletion Shv : SSet.{1})).surjective b.1
  have h₁ : Φ.app (op ⦋0⦌) b = a :=
    ConcreteCategory.congr_hom (congr_app (IsIso.inv_hom_id Φ) (op ⦋0⦌)) a
  have h₂ : functionSpaceVertexEquiv Shv Shv (G ≫ hypercompletionInclusion Shv) =
      functionSpaceVertexEquiv Shv Shv (𝟙 _) := by
    refine (functionSpaceVertexEquiv_post G (hypercompletionInclusion Shv)).symm.trans ?_
    rw [hG]
    refine Eq.trans ?_ (congrArg Subtype.val h₁)
    exact (ConcreteCategory.congr_hom
      (congr_app (geometricFunctorsHypercompletionMap_ι hL Shv) (op ⦋0⦌)) b).symm
  have h₃ := (functionSpaceVertexEquiv Shv Shv).injective h₂
  intro d z _
  exact (congrArg (· ∈ (hypercompletion Shv).obj d)
    (ConcreteCategory.congr_hom (congr_app h₃ d) z)).mp (G.app d z).2

/-! ### Spaces -/

-- The hypothesis of the theorems on the hypercompletion holds for the ∞-topos of spaces.
example : ∃ L : spaces.{0} ⟶ (fullSubcategory spaces.{0} (hypercompleteObjects spaces.{0}) :
    SSet.{1}), IsAccessibleLeftExactLocalization (hypercompleteObjects spaces.{0}) L :=
  isInfinityTopos_spaces.exists_isAccessibleLeftExactLocalization_hypercompleteObjects
    (hypercompletion_eq_top_iff.2 fun _ hf ↦ IsNConnective.isIso_homMk_spaces hf)

open CotopologicalLocalizations in
-- The final objects of `spaces` form an ∞-topos, and some discrete space is not final.
example : IsInfinityTopos.{0, 1} Finals ∧
    ∃ T : spaces.{0} _⦋0⦌, IsTruncatedObject 0 T ∧ ¬ finals (HomotopyCategory.mk T) := by
  refine ⟨finals_localization.isInfinityTopos isInfinityTopos_spaces, ?_⟩
  by_contra! h
  exact not_cotopological
    (finals_localization.isCotopologicalLocalization_of_isTruncatedObject isInfinityTopos_spaces h)

end

end HigherToposTheoryExamples.HypercompletionLocalization
