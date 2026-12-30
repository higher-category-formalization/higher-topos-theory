module

public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Colimits in products of simplicial sets

For [HTT Lemma 5.3.4.10(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=416),
the undercategory of a diagram into a product is the product of the
undercategories of its projections. This compares the actual cocone
vertices and gives the pointwise criterion for colimits, including empty
products and empty indexing diagrams.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary boundaryFirstVertex)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {ι : Type u} {C : ι → SSet.{u}} {K : SSet.{u}}

private abbrev projectedCocones (p : K ⟶ ∏ᶜ C) (i : ι) :=
  simplicialUndercategory (p ≫ Pi.π C i)

private abbrev coconeProjection (p : K ⟶ ∏ᶜ C) (i : ι) :
    simplicialUndercategory p ⟶ projectedCocones p i :=
  simplicialUndercategoryPostcomp p (Pi.π C i)

private theorem coconeProjection_hom_ext {Z : SSet.{u}} (p : K ⟶ ∏ᶜ C)
    (f g : Z ⟶ simplicialUndercategory p)
    (h : ∀ i, f ≫ coconeProjection p i = g ≫ coconeProjection p i) : f = g := by
  apply (simplicialUndercategoryHomEquiv p Z).injective
  apply Subtype.ext
  apply Pi.hom_ext
  intro i
  rw [← simplicialUndercategoryHomEquiv_postcomp, ← simplicialUndercategoryHomEquiv_postcomp, h i]

private def liftProductCocones {Z : SSet.{u}} (p : K ⟶ ∏ᶜ C)
    (f : ∀ i, Z ⟶ projectedCocones p i) : Z ⟶ simplicialUndercategory p :=
  (simplicialUndercategoryHomEquiv p Z).symm
    ⟨Pi.lift (fun i ↦ (simplicialUndercategoryHomEquiv (p ≫ Pi.π C i) Z (f i)).val), by
      apply Pi.hom_ext
      intro i
      rw [Category.assoc, Pi.lift_comp_π]
      exact (simplicialUndercategoryHomEquiv (p ≫ Pi.π C i) Z (f i)).property⟩

private theorem liftProductCocones_comp_projection {Z : SSet.{u}} (p : K ⟶ ∏ᶜ C)
    (f : ∀ i, Z ⟶ projectedCocones p i) (i : ι) :
    liftProductCocones p f ≫ coconeProjection p i = f i := by
  apply (simplicialUndercategoryHomEquiv (p ≫ Pi.π C i) Z).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_postcomp, liftProductCocones, Equiv.apply_symm_apply,
    Pi.lift_comp_π]

/-- The actual Book undercategory of a diagram in a product is the product
of the undercategories of the projected diagrams. -/
def simplicialUndercategoryPiIso (p : K ⟶ ∏ᶜ C) :
    simplicialUndercategory p ≅ ∏ᶜ (fun i ↦ simplicialUndercategory (p ≫ Pi.π C i)) where
  hom := Pi.lift (coconeProjection p)
  inv := liftProductCocones p (Pi.π (projectedCocones p))
  hom_inv_id := by
    apply coconeProjection_hom_ext p
    intro i
    rw [Category.assoc, liftProductCocones_comp_projection, Pi.lift_comp_π, Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_comp_π, liftProductCocones_comp_projection, Category.id_comp]

/-- The isomorphism uses the actual postcomposition map to each factor. -/
@[reassoc (attr := simp)]
theorem simplicialUndercategoryPiIso_hom_π (p : K ⟶ ∏ᶜ C) (i : ι) :
    (simplicialUndercategoryPiIso p).hom ≫ Pi.π _ i =
      simplicialUndercategoryPostcomp p (Pi.π C i) := by
  change Pi.lift (coconeProjection p) ≫ Pi.π _ i = coconeProjection p i
  exact Pi.lift_comp_π _ _

private theorem productVertex_ext {x y : (∏ᶜ C) _⦋0⦌}
    (h : ∀ i, (Pi.π C i).app (op ⦋0⦌) x = (Pi.π C i).app (op ⦋0⦌) y) : x = y := by
  apply yonedaEquiv.symm.injective
  apply Pi.hom_ext
  intro i
  rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h i]

/-- Initiality of a vertex in a simplicial product is detected in every factor. -/
theorem isInitial_pi_iff (x : (∏ᶜ C) _⦋0⦌) :
    IsInitial (∏ᶜ C) x ↔ ∀ i, IsInitial (C i) ((Pi.π C i).app (op ⦋0⦌) x) := by
  constructor
  · classical
    intro h i
    apply isInitial_iff_boundary.2
    intro n f hf
    let a (j : ι) : (∂Δ[n + 1] : SSet.{u}) ⟶ C j :=
      if e : j = i then f ≫ eqToHom (congrArg C e.symm) else
        SSet.const ((Pi.π C j).app (op ⦋0⦌) x)
    have hai : a i = f := by simp [a]
    have ha : (Pi.lift a).app (op ⦋0⦌) (boundaryFirstVertex n) = x := by
      apply productVertex_ext
      intro j
      change (Pi.lift a ≫ Pi.π C j).app (op ⦋0⦌) (boundaryFirstVertex n) =
        (Pi.π C j).app (op ⦋0⦌) x
      rw [Pi.lift_comp_π]
      by_cases hji : j = i
      · subst j
        rw [hai, hf]
      · simp [a, hji, SimplexCategory.const_eq_id]
    obtain ⟨g, hg⟩ := isInitial_iff_boundary.1 h n (Pi.lift a) ha
    exact ⟨g ≫ Pi.π C i, by rw [← Category.assoc, hg, Pi.lift_comp_π, hai]⟩
  · intro h
    apply isInitial_iff_boundary.2
    intro n f hf
    have hi (i : ι) : ∃ g : Δ[n + 1] ⟶ C i, ∂Δ[n + 1].ι ≫ g = f ≫ Pi.π C i :=
      isInitial_iff_boundary.1 (h i) n (f ≫ Pi.π C i) (by
        change (Pi.π C i).app (op ⦋0⦌) (f.app (op ⦋0⦌) (boundaryFirstVertex n)) = _
        rw [hf])
    choose g hg using hi
    refine ⟨Pi.lift g, Pi.hom_ext _ _ (fun i ↦ ?_)⟩
    rw [Category.assoc, Pi.lift_comp_π, hg]

/-- A specified cocone vertex in the product is colimiting exactly when
each of its projected cocone vertices is colimiting. -/
theorem isInfinityColimit_pi_iff (p : K ⟶ ∏ᶜ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ ∀ i, IsInfinityColimit (p ≫ Pi.π C i)
      ((simplicialUndercategoryPostcomp p (Pi.π C i)).app (op ⦋0⦌) c) := by
  rw [IsInfinityColimit, isInitial_iff_of_iso (simplicialUndercategoryPiIso p), isInitial_pi_iff]
  apply forall_congr'
  intro i
  change IsInitial _ (((simplicialUndercategoryPiIso p).hom ≫ Pi.π _ i).app (op ⦋0⦌) c) ↔ _
  rw [simplicialUndercategoryPiIso_hom_π]
  rfl

/-- A whole cocone in a product is colimiting exactly when each actual
projected cocone is colimiting. -/
theorem isColimitDiagram_pi_iff (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ ∏ᶜ C) :
    IsColimitDiagram f ↔ ∀ i, IsColimitDiagram (f ≫ Pi.π C i) := by
  let p := simplicialJoinInl K Δ[0] ≫ f
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩
  change IsInfinityColimit p c ↔ _
  rw [isInfinityColimit_pi_iff]
  apply forall_congr'
  intro i
  rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
  unfold c
  rw [Equiv.apply_symm_apply]

/-- Colimits of the projected diagrams assemble to a colimit of the actual
diagram in the product. -/
theorem exists_isInfinityColimit_pi (p : K ⟶ ∏ᶜ C)
    (h : ∀ i, ∃ c, IsInfinityColimit (p ≫ Pi.π C i) c) :
    ∃ c, IsInfinityColimit p c := by
  choose c hc using h
  let f := Pi.lift (fun i ↦ (simplicialUndercategoryVertexEquiv _ (c i)).val)
  have hf : simplicialJoinInl K Δ[0] ≫ f = p := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_comp_π]
    exact (simplicialUndercategoryVertexEquiv _ (c i)).property
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨f, hf⟩, ?_⟩
  rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  apply (isColimitDiagram_pi_iff f).2
  intro i
  rw [Pi.lift_comp_π]
  exact (isInfinityColimit_iff_isColimitDiagram _ _).1 (hc i)

/-- The actual simplicial product of quasicategories is a quasicategory. -/
theorem quasicategory_pi_of_factors (h : ∀ i, (C i).Quasicategory) :
    (∏ᶜ C).Quasicategory where
  hornFilling' n i f h₀ hₙ := by
    have hf (j : ι) : ∃ g : Δ[n + 2] ⟶ C j, Λ[n + 2, i].ι ≫ g = f ≫ Pi.π C j := by
      let := h j
      exact (SSet.Quasicategory.hornFilling h₀ hₙ (f ≫ Pi.π C j)).imp (fun _ hg ↦ hg.symm)
    choose g hg using hf
    refine ⟨Pi.lift g, Pi.hom_ext _ _ (fun j ↦ ?_)⟩
    rw [Category.assoc, Pi.lift_comp_π, hg]

/-- HTT Lemma 5.3.4.10(1). If each factor admits the colimit of every
κ-filtered diagram, the product admits those colimits. The pointwise
argument applies to any family in the simplicial universe. -/
theorem exists_isInfinityColimit_pi_of_isKappaFiltered {κ : Cardinal.{v}}
    (h : ∀ i, ∀ ⦃K : SSet.{u}⦄, IsKappaFiltered K κ → ∀ p : K ⟶ C i,
      ∃ c, IsInfinityColimit p c)
    (hK : IsKappaFiltered K κ) (p : K ⟶ ∏ᶜ C) :
    ∃ c, IsInfinityColimit p c :=
  exists_isInfinityColimit_pi p fun i ↦ h i hK (p ≫ Pi.π C i)

end

end HigherToposTheory
