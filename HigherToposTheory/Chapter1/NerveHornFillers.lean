module

public import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Unique inner horn fillers for nerves

The forward implication of HTT Proposition 1.1.2.2 follows from the strict
Segal condition on ordinary nerves. Each inner horn contains the spine, so
two fillers of the same horn map have the same spine.
-/

public section

open CategoryTheory SimplexCategory
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- In a strict Segal simplicial set every map from an inner horn has a unique
extension along the horn inclusion. -/
theorem strictSegal_existsUnique_innerHornFiller {X : SSet.{u}} (segal : X.StrictSegal)
    {n : ℕ} {i : Fin (n + 1)} (h₀ : 0 < i) (hₙ : i < Fin.last n)
    (f : (Λ[n, i] : SSet.{u}) ⟶ X) :
    ∃! g : Δ[n] ⟶ X, Λ[n, i].ι ≫ g = f := by
  let := segal.quasicategory
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h₀ hₙ f
  refine ⟨g, hg.symm, ?_⟩
  intro g' hg'
  match n with
  | 0 | 1 => omega
  | n + 2 =>
    apply SSet.yonedaEquiv.injective
    apply segal.spineInjective
    ext k
    let hornSpine := SSet.horn.spineId i h₀ hₙ
    have includedEdge := congrArg (fun p : SSet.Path (Δ[n + 2] : SSet.{u}) (n + 2) ↦ p.arrow k)
      (SSet.horn.spineId_map_hornInclusion i h₀ hₙ)
    have edgeAgreement := congrArg (fun h : (Λ[n + 2, i] : SSet.{u}) ⟶ X ↦
      h.app _ (hornSpine.arrow k)) (hg'.trans hg)
    change (X.spine (n + 2) (SSet.yonedaEquiv g')).arrow k =
      (X.spine (n + 2) (SSet.yonedaEquiv g)).arrow k
    simp only [SSet.spine_arrow, SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_map]
    change (Λ[n + 2, i].ι.app _) (hornSpine.arrow k) =
      SSet.stdSimplex.objEquiv.symm (mkOfSucc k) at includedEdge
    rw [← includedEdge]
    exact edgeAgreement

/-- A simplicial set isomorphic to the nerve of an ordinary category has
unique inner horn fillers, as in HTT Proposition 1.1.2.2 (1) ⇒ (2). -/
theorem existsUnique_innerHornFiller_of_iso_nerve {C : Type u} [Category.{v} C]
    {X : SSet.{max u v}} (e : X ≅ nerve C)
    {n : ℕ} {i : Fin (n + 1)} (h₀ : 0 < i) (hₙ : i < Fin.last n)
    (f : (Λ[n, i] : SSet.{max u v}) ⟶ X) :
    ∃! g : Δ[n] ⟶ X, Λ[n, i].ι ≫ g = f := by
  obtain ⟨g, hg, unique⟩ :=
    strictSegal_existsUnique_innerHornFiller (Nerve.strictSegal C) h₀ hₙ (f ≫ e.hom)
  refine ⟨g ≫ e.inv, ?_, ?_⟩
  · simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      congrArg (fun h ↦ h ≫ e.inv) hg
  · intro g' hg'
    have h : g' ≫ e.hom = g := unique _ (by
      change Λ[n, i].ι ≫ (g' ≫ e.hom) = f ≫ e.hom
      rw [← Category.assoc, hg'])
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      congrArg (fun h ↦ h ≫ e.inv) h

end HigherToposTheory
