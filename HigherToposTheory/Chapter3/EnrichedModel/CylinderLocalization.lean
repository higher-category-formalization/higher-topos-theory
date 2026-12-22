module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedLocalizationUniversal
public import HigherToposTheory.Chapter3.EnrichedModel.MappingCylinder
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# Localizing a retraction at morphisms sent to identities

[HTT Lemma A.3.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=911), April 2017,
printed pp. 893–894, concerns the retraction `j` of the categorical mapping cylinder `M`
of `f : C ⟶ D` onto `D`, and a family `W` of morphisms of `M` that `j` sends to identities.

This file has the formal part of that lemma. For any functor `j : M ⟶ D` sending the
members of a family to identities, `retractionLocalization` is the canonical extension
`M[W⁻¹] ⟶ D`. If `j` has a section `s`, this extension is a weak equivalence if and only
if `g` and `j ≫ s ≫ g` have the same class in `hCat_S` for every `g : M ⟶ A` that carries
the family to equivalences. This is the condition that the source verifies for the mapping
cylinder, with a rectification theorem for diagrams (Proposition A.3.4.12). That last step
is not proved here.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

section Extension

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- The functor `[1] ⟶ D` classifying the identity of the object `d`. -/
def identityEdge {D : EnrichedCat.{w,u,w} V} (d : D) : walkingArrow.{w} (𝟙_ V) ⟶ D :=
  WalkingArrow.desc (𝟙_ V) d d (eId V d)

variable (V) in
/-- The functor from the walking isomorphism to the point. -/
def walkingIsomorphismToPoint : walkingIsomorphism.{w} V ⟶ point.{w} V where
  obj _ := PUnit.unit
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    change (λ_ (𝟙_ V)).hom ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ V)).hom
    rw [id_tensorHom_id, Category.comp_id, Category.id_comp]

theorem walkingArrowToIsomorphism_constant {D : EnrichedCat.{w,u,w} V} (d : D) :
    walkingArrowToIsomorphism V ≫ walkingIsomorphismToPoint V ≫ selectObject V d =
      identityEdge d := by
  refine WalkingArrow.ext (𝟙_ V) rfl rfl ?_
  change (𝟙 _ ≫ 𝟙 _ ≫ eId V d) ≫ 𝟙 _ = eId V d
  simp

variable [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] [HasPushouts (EnrichedCat.{w,u,w} V)]
  {E M D : EnrichedCat.{w,u,w} V} {i : walkingArrow (𝟙_ V) ⟶ E}
  (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
  {W : Type w} {ψ : W → (walkingArrow (𝟙_ V) ⟶ M)} (j : M ⟶ D) (d : W → D)
  (hj : ∀ w, ψ w ≫ j = identityEdge (d w))

/-- A functor `j : M ⟶ D` that sends each member of the family to an identity extends
canonically to `M[W⁻¹]`: on the copy of `E` attached along `ψ w` the extension is constant
at the object `d w`. -/
def retractionLocalization : enrichedLocalization i ψ ⟶ D :=
  enrichedLocalizationDesc j
    (fun w ↦ e ≫ walkingIsomorphismToPoint V ≫ selectObject V (d w)) fun w ↦ by
      rw [reassoc_of% he, walkingArrowToIsomorphism_constant, hj]

@[reassoc (attr := simp)]
theorem toEnrichedLocalization_retractionLocalization :
    toEnrichedLocalization i ψ ≫ retractionLocalization e he j d hj = j :=
  toEnrichedLocalization_desc _ _ _

end Extension

section Criterion

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory (EnrichedCat.{w,u,w} V)]
  [(weakEquivalences V).IsMonoidal] [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
  (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInvert : EnrichedInvertibility (V := V))
  {E M D : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
  [Cofibration i] [WeakEquivalence e] [IsCofibrant (walkingArrow.{w} (𝟙_ V))]
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ M)) (j : M ⟶ D) (d : W → D)
  (hj : ∀ w, ψ w ≫ j = identityEdge (d w)) (s : D ⟶ M) (hs : s ≫ j = 𝟙 D)

include hW hProper hInvert hs in
/-- The reduction in the proof of HTT Lemma A.3.5.6. Let `j : M ⟶ D` have a section `s`
and send the members of the family to identities. Then `M[W⁻¹] ⟶ D` is a weak equivalence
if and only if every `g : M ⟶ A` that carries the family to equivalences has the same class
in `hCat_S` as `j ≫ s ≫ g`. -/
theorem weakEquivalence_retractionLocalization_iff :
    WeakEquivalence (retractionLocalization (i := i) (ψ := ψ) e he j d hj) ↔
      ∀ ⦃A : EnrichedCat.{w,u,w} V⦄ (g : M ⟶ A),
        (∀ w, IsIso (localizedClassifiedEdge (ψ w ≫ g))) →
          (toHoEnrichedCat V).map (j ≫ s ≫ g) = (toHoEnrichedCat V).map g := by
  let L := toHoEnrichedCat V
  let J := toEnrichedLocalization i ψ
  let r := retractionLocalization (i := i) (ψ := ψ) e he j d hj
  have hJr : J ≫ r = j := toEnrichedLocalization_retractionLocalization e he j d hj
  have : Epi (L.map J) :=
    epi_toHoEnrichedCat_map_toEnrichedLocalization hW hProper hInvert i e he ψ
  have h₁ : L.map (s ≫ J) ≫ L.map r = 𝟙 _ := by
    rw [← L.map_comp, Category.assoc, hJr, hs, L.map_id]
  constructor
  · intro hr A g hg
    have : IsIso (L.map r) := (weakEquivalence_iff_localization_isIso r).1 hr
    have h₂ : L.map r ≫ L.map (s ≫ J) = 𝟙 _ := by
      rw [← cancel_mono (L.map r), Category.assoc, h₁, Category.comp_id, Category.id_comp]
    obtain ⟨χ, hχ⟩ : L.map g ∈ Set.range (fun χ ↦ L.map J ≫ χ) := by
      rw [enrichedLocalization_precomp_range hW hProper hInvert i e he ψ A]
      intro w
      obtain ⟨a⟩ := inducedHoFunctor_map hW g
      exact (NatIso.isIso_map_iff a _).2 ((isIso_localizedClassifiedEdge_comp_iff _ _).1 (hg w))
    change L.map _ = L.map g
    change L.map J ≫ χ = L.map g at hχ
    rw [L.map_comp, L.map_comp, ← hχ, ← L.map_comp_assoc s, ← hJr, L.map_comp, Category.assoc,
      reassoc_of% h₂]
  · intro H
    have h₂ : L.map r ≫ L.map (s ≫ J) = 𝟙 _ := by
      rw [← cancel_epi (L.map J), ← L.map_comp_assoc, hJr, ← L.map_comp, Category.comp_id]
      exact H J (isIso_localizedClassifiedEdge_toEnrichedLocalization i ψ hW e he)
    exact (weakEquivalence_iff_localization_isIso r).2 ⟨L.map (s ≫ J), h₂, h₁⟩

end Criterion

section MappingCylinder

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] [HasInitial V] {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D)

/-- The categorical mapping cylinder of HTT Lemma A.3.5.6 as an object of the category of
enriched categories. -/
def cylinder : EnrichedCat.{w,u,w} V := EnrichedCat.of V (EnrichedMappingCylinder F)

/-- The canonical retraction of the mapping cylinder onto the target. -/
def cylinderRetraction : cylinder F ⟶ D := EnrichedMappingCylinder.collapse F

/-- The inclusion of the target in the mapping cylinder. -/
def cylinderSection : D ⟶ cylinder F := EnrichedMappingCylinder.targetInclusion F

theorem cylinderSection_retraction : cylinderSection F ≫ cylinderRetraction F = 𝟙 D :=
  EnrichedMappingCylinder.targetInclusion_comp_collapse F

/-- The morphism `c ⟶ F c` of the mapping cylinder classifying the identity of `F c`. -/
def cylinderEdge (c : C) : walkingArrow.{w} (𝟙_ V) ⟶ cylinder F :=
  WalkingArrow.desc (𝟙_ V) (EnrichedMappingCylinder.source F c)
    (EnrichedMappingCylinder.target F (F.obj c)) (EnrichedMappingCylinder.bridge F c)

/-- The retraction sends the edge `c ⟶ F c` to the identity of `F c`. -/
theorem cylinderEdge_retraction (c : C) :
    cylinderEdge F c ≫ cylinderRetraction F = identityEdge (F.obj c) := by
  refine WalkingArrow.ext (𝟙_ V) rfl rfl ?_
  exact (Category.comp_id _).trans (EnrichedMappingCylinder.bridge_collapse F c)

end MappingCylinder

end

end HigherToposTheory.EnrichedModel
