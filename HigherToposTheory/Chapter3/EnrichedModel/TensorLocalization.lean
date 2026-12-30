module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedLocalization
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedTensorProduct

/-!
# Localization and the tensor product of enriched categories

[HTT Lemma A.3.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=914), April 2017,
printed p. 896.

Let `C` and `D` be enriched categories and let `ψ : W → Map([1]_S, C)` be a family of morphisms
of `C`. Let `W'` be the family of the morphisms `w ⊗ id_d` of `C ⊗ D`, for `w ∈ W` and `d ∈ D`;
here `w ⊗ id_d` is the image of `w` under the slice `C ⟶ C ⊗ D`, `c ↦ (c, d)`
(`EnrichedTensor.inl`). HTT Lemma A.3.5.14 states that the canonical map
`(C ⊗ D)[W'⁻¹] ⟶ C[W⁻¹] ⊗ D` is a weak equivalence.

This file builds the tensor product as an object of `EnrichedCat` (`tensorObj`), the family `W'`
(`tensorFamily`), and the canonical map (`tensorLocalizationMap`). It extends
`C ⊗ D ⟶ C[W⁻¹] ⊗ D` and sends the copy of `E` attached along `w ⊗ id_d` to the copy attached
along `w`, placed in the slice at `d`. The statement of the lemma is `TensorLocalizationLemma`;
like the source, it assumes that `i` is a cofibration followed by a weak equivalence onto the
walking isomorphism (HTT Section A.3.5, printed pp. 891–892).
Its proof in the source uses Lemma A.3.4.6, Corollary A.3.4.11 and Propositions A.3.4.13 and
A.3.5.5; it is proved for every excellent base in `Chapter3/EnrichedModel/TensorLocalizationProof`
(`weakEquivalence_tensorLocalizationMap`, `tensorLocalizationLemma`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory HomotopicalAlgebra

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

section Tensor

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

/-- The tensor product `C ⊗ D` as an object of `EnrichedCat`. -/
def tensorObj (C D : EnrichedCat.{w,u,w} V) : EnrichedCat.{w,u,w} V :=
  EnrichedCat.of V (EnrichedTensor C D)

/-- The functoriality of `C ⊗ D` in both variables. -/
def tensorMap {C C' D D' : EnrichedCat.{w,u,w} V} (F : C ⟶ C') (G : D ⟶ D') :
    tensorObj C D ⟶ tensorObj C' D' :=
  EnrichedTensor.map V F G

/-- The slice `C ⟶ C ⊗ D`, `c ↦ (c, d)`. -/
def tensorInl {C D : EnrichedCat.{w,u,w} V} (d : D) : C ⟶ tensorObj C D :=
  EnrichedTensor.inl V (C := C) d

/-- The slices are natural in the first variable. -/
theorem tensorInl_tensorMap {C C' D : EnrichedCat.{w,u,w} V} (F : C ⟶ C') (d : D) :
    tensorInl d ≫ tensorMap F (𝟙 D) = F ≫ tensorInl d := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun c c' ↦ ?_
  change (((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d)) ≫ (F.map c c' ⊗ₘ 𝟙 _)) ≫ 𝟙 _ =
    F.map c c' ≫ (ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d)
  rw [Category.comp_id, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id, rightUnitor_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]

end Tensor

section Localization

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [HasPushouts (EnrichedCat.{w,u,w} V)]
  {E C : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C)) (D : EnrichedCat.{w,u,w} V)

/-- HTT Lemma A.3.5.14: the family `W'` of the morphisms `w ⊗ id_d` of `C ⊗ D`. -/
def tensorFamily (q : W × D) : walkingArrow (𝟙_ V) ⟶ tensorObj C D :=
  ψ q.1 ≫ tensorInl q.2

/-- HTT Lemma A.3.5.14: the canonical map `(C ⊗ D)[W'⁻¹] ⟶ C[W⁻¹] ⊗ D`. -/
def tensorLocalizationMap :
    enrichedLocalization i (tensorFamily ψ D) ⟶ tensorObj (enrichedLocalization i ψ) D :=
  enrichedLocalizationDesc (tensorMap (toEnrichedLocalization i ψ) (𝟙 D))
    (fun q ↦ enrichedLocalizationCell i ψ q.1 ≫ tensorInl q.2) fun q ↦ by
      rw [enrichedLocalizationCell_condition_assoc, tensorFamily, Category.assoc,
        tensorInl_tensorMap]

@[reassoc (attr := simp)]
theorem toEnrichedLocalization_tensorLocalizationMap :
    toEnrichedLocalization i (tensorFamily ψ D) ≫ tensorLocalizationMap i ψ D =
      tensorMap (toEnrichedLocalization i ψ) (𝟙 D) :=
  toEnrichedLocalization_desc _ _ _

variable (V) in
/-- The statement of HTT Lemma A.3.5.14 for the attachment `i : [1]_S ⟶ E`: if `i` is a
cofibration and the canonical map `[1]_S ⟶ [1]_S^≃` factors as `i` followed by a weak equivalence
`E ⟶ [1]_S^≃` (the convention of HTT Section A.3.5, printed pp. 891–892), then for all `C`, `D`
and families `ψ`, the canonical map `(C ⊗ D)[W'⁻¹] ⟶ C[W⁻¹] ⊗ D` is a weak equivalence of enriched
categories.

The hypotheses on `i` are needed: for an arbitrary `i` the map `tensorLocalizationMap` is still
defined, but it need not be a weak equivalence (for ordinary categories, take for `i` the
inclusion of `[1]` into `[1]` with an extra isolated object; this `E` admits no weak equivalence
to `[1]^≃`). -/
def TensorLocalizationLemma [ModelCategory (EnrichedCat.{w,u,w} V)] : Prop :=
  Cofibration i → ∀ e : E ⟶ walkingIsomorphism V, WeakEquivalence e →
    i ≫ e = walkingArrowToIsomorphism V →
    ∀ (C D : EnrichedCat.{w,u,w} V) (W : Type w) (ψ : W → (walkingArrow (𝟙_ V) ⟶ C)),
      WeakEquivalence (tensorLocalizationMap i ψ D)

end Localization

end

end HigherToposTheory.EnrichedModel
