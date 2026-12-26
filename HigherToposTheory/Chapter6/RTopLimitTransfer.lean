module

public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
public import HigherToposTheory.Chapter5.PrRKappaLimits

/-!
# Limits in `RTop` from limits in `Ĉat∞`

The printed proof of [HTT Theorem 6.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=622)
(April 9, 2017, printed pp. 604 and 609–610) ends: "Since `RTop` is a subcategory of `Ĉat∞` and
`q` is a limit diagram in `Ĉat∞`, this reduces immediately to the statement of Proposition
6.3.3.8." This file formalizes that reduction for an arbitrary class of diagram shapes.

* `mem_rTop_of_forall_edge` and `isEdgeDeterminedSubcomplex_rTop`: `RTop ⊆ Ĉat∞` is a
  subcategory in the sense of HTT §1.2.11, so a map into `Ĉat∞` factors through `RTop` as soon as
  each of its edges does.
* `IsClosedUnderLimitDiagramsOfShape`: a limit diagram in `Ĉat∞` of a diagram of shape `K` in a
  subcategory `D` lies in `D`, and every functor into its cone point whose composites with the legs
  come from a cone in `D` is a morphism of `D`. For `D = RTop` this is the conjunction of the
  assertions of the printed proof that the cone point is an ∞-topos, that the legs are geometric
  morphisms (HTT Proposition 6.3.3.5) and HTT Proposition 6.3.3.8.
* `admitsLimit_and_preservesLimit_of_isClosedUnderLimitDiagramsOfShape`: for an edge-determined
  subcategory `D` closed under limit diagrams of shape `K`, every diagram of shape `K` in `D` has
  a limit in `D` which is a limit in `Ĉat∞`, and the inclusion `D ⊆ Ĉat∞` preserves limits of
  shape `K`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

open ProperGeometricMorphisms

noncomputable section

private theorem map_comp_apply' {X : SSet.{u + 2}} {a b c : SimplexCategory}
    (f : a ⟶ b) (g : b ⟶ c) (x : X.obj (op c)) :
    X.map f.op (X.map g.op x) = X.map (f ≫ g).op x := by
  rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]

private theorem map_id_apply' {X : SSet.{u + 2}} {a : SimplexCategory} (x : X.obj (op a)) :
    X.map (𝟙 a).op x = x := by
  rw [op_id, X.map_id]; rfl

/-- A simplex of `Ĉat∞` lies in `RTop` as soon as each of its edges does. -/
theorem mem_rTop_of_forall_edge {n : SimplexCategory} (x : (largeCatInfinity.{u}).obj (op n))
    (h : ∀ α : ⦋1⦌ ⟶ n, (largeCatInfinity.{u}).map α.op x ∈ rTop.{u}.obj (op ⦋1⦌)) :
    x ∈ rTop.{u}.obj (op n) := by
  refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
  · have h₀ := (h (SimplexCategory.const ⦋1⦌ n i)).1 0
    rw [map_comp_apply'] at h₀
    have hc : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.const ⦋1⦌ n i =
        SimplexCategory.const ⦋0⦌ n i := by
      ext k; fin_cases k; rfl
    rwa [hc] at h₀
  · have h₁ := (h α).2 (𝟙 ⦋1⦌)
    rwa [map_id_apply'] at h₁

/-- **`RTop ⊆ Ĉat∞` is edge-determined** (it is a subcategory in the sense of HTT §1.2.11). -/
theorem isEdgeDeterminedSubcomplex_rTop : IsEdgeDeterminedSubcomplex rTop.{u} := by
  intro T χ h
  rintro ⟨n⟩ _ ⟨σ, rfl⟩
  refine mem_rTop_of_forall_edge _ fun α ↦ ?_
  have he := h (SSet.yonedaEquiv.symm (T.map α.op σ))
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply] at he
  have hnat : (largeCatInfinity.{u}).map α.op (χ.app (op n) σ) = χ.app _ (T.map α.op σ) :=
    (ConcreteCategory.congr_hom (χ.naturality α.op) σ).symm
  rw [hnat]
  exact he

/-- A subcategory `D ⊆ Ĉat∞` is closed under limit diagrams of shape `K` if every limit diagram
in `Ĉat∞` of a diagram of shape `K` in `D` lies in `D`, and every edge of the overcategory from a
cone in `D` to it has its apex edge in `D`: a functor into the limit whose composites with the
projections are morphisms of `D` is a morphism of `D`. -/
@[expose] def IsClosedUnderLimitDiagramsOfShape (D : (largeCatInfinity.{u}).Subcomplex)
    (K : SSet.{u + 2}) : Prop :=
  ∀ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u},
    Subcomplex.range (simplicialJoinInr _ K ≫ c) ≤ D → IsLimitDiagram c →
      Subcomplex.range c ≤ D ∧
        ∀ F : simplicialJoin (Δ[1] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u},
          simplicialJoinInr _ K ≫ F = simplicialJoinInr _ K ≫ c →
          Subcomplex.range
              (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ F) ≤ D →
          simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ F = c →
          Subcomplex.range (simplicialJoinInl _ K ≫ F) ≤ D

/-- Closure under small limit diagrams is closure under limit diagrams of every small shape. -/
theorem IsClosedUnderSmallLimitDiagrams.isClosedUnderLimitDiagramsOfShape
    {D : (largeCatInfinity.{u}).Subcomplex} (hD : IsClosedUnderSmallLimitDiagrams D)
    (K : SSet.{u + 2}) [FunctorToTypes.Small.{u} K] : IsClosedUnderLimitDiagramsOfShape D K :=
  fun c hp hc ↦ hD c hp hc

/-- **Limits in a subcategory of `Ĉat∞` from limits in `Ĉat∞`.** Let `D ⊆ Ĉat∞` be an
edge-determined subcategory which is closed under limit diagrams of a small shape `K`. Since
`Ĉat∞` admits small limits (`largeCatInfinityHasSmallLimits`), every diagram of shape `K` in `D`
has a limit in `D` which is also a limit in `Ĉat∞`, and the inclusion `D ⊆ Ĉat∞` carries every
limit diagram of shape `K` in `D` to a limit diagram. -/
theorem admitsLimit_and_preservesLimit_of_isClosedUnderLimitDiagramsOfShape
    {D : (largeCatInfinity.{u}).Subcomplex} (hD : IsEdgeDeterminedSubcomplex D)
    {K : SSet.{u + 2}} [hK : FunctorToTypes.Small.{u} K]
    (hClosed : IsClosedUnderLimitDiagramsOfShape D K) :
    (∀ d : K ⟶ (D : SSet.{u + 2}),
      ∃ q₀ : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (D : SSet.{u + 2}),
        simplicialJoinInr _ K ≫ q₀ = d ∧ IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ D.ι)) ∧
      ∀ q' : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (D : SSet.{u + 2}),
        IsLimitDiagram q' → IsLimitDiagram (q' ≫ D.ι) := by
  have hExists : ∀ d : K ⟶ (D : SSet.{u + 2}),
      ∃ q₀ : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (D : SSet.{u + 2}),
        simplicialJoinInr _ K ≫ q₀ = d ∧ IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ D.ι) := by
    intro d
    obtain ⟨c, hcp, hc⟩ := largeCatInfinityHasSmallLimits (d ≫ D.ι)
    have hp : Subcomplex.range (simplicialJoinInr _ K ≫ c) ≤ D := by
      rw [hcp]
      rintro _ _ ⟨k, rfl⟩
      exact (d.app _ k).property
    obtain ⟨hcD, hF⟩ := hClosed c hp hc
    have hlift : Subcomplex.lift c hcD ≫ D.ι = c := Subcomplex.lift_ι _ _
    refine ⟨Subcomplex.lift c hcD, ?_, ?_, ?_⟩
    · apply (cancel_mono D.ι).1
      exact (Category.assoc _ _ _).trans ((congrArg _ hlift).trans hcp)
    · refine isLimitDiagram_of_isEdgeDeterminedSubcomplex hD _
        (by rw [hlift]; exact hc) fun F hFinr h1 h0 ↦ ?_
      rw [hlift] at hFinr h0
      exact hF F hFinr h1 h0
    · rw [hlift]
      exact hc
  refine ⟨hExists, fun q' hq' ↦ ?_⟩
  obtain ⟨q₀, hd, hq₀, hq₀S⟩ := hExists (simplicialJoinInr _ K ≫ q')
  exact isLimitDiagram_comp_ι_of_isLimitDiagram q' q₀ hd.symm hq' hq₀ hq₀S

/-- **The reduction at the end of the printed proof of HTT Theorem 6.3.3.1.** If `RTop` is closed
under limit diagrams of a small shape `K` in `Ĉat∞`, then every diagram of shape `K` in `RTop`
has a limit in `RTop` which is a limit in `Ĉat∞`, and the inclusion `RTop ⊆ Ĉat∞` preserves
limits of shape `K`. -/
theorem rTop_admitsLimit_and_preservesLimit_of_isClosedUnderLimitDiagramsOfShape
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (hClosed : IsClosedUnderLimitDiagramsOfShape rTop.{u} K) :
    (∀ d : K ⟶ (rTop.{u} : SSet.{u + 2}),
      ∃ q₀ : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (rTop.{u} : SSet.{u + 2}),
        simplicialJoinInr _ K ≫ q₀ = d ∧ IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ rTop.{u}.ι)) ∧
      ∀ q' : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (rTop.{u} : SSet.{u + 2}),
        IsLimitDiagram q' → IsLimitDiagram (q' ≫ rTop.{u}.ι) :=
  admitsLimit_and_preservesLimit_of_isClosedUnderLimitDiagramsOfShape
    isEdgeDeterminedSubcomplex_rTop hClosed

end

end HigherToposTheory
