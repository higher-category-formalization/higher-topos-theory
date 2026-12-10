module

public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Comparing simplicial sets with unique inner horn fillers

In the reconstruction direction of HTT Proposition 1.1.2.2, the comparison
with an ordinary nerve is bijective in all degrees once it is bijective in
degrees zero and one. In each higher degree, lift the faces of an inner
horn and check compatibility on their overlaps. The unique extensions
identify the top simplices.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Every map from an inner horn extends uniquely across its standard
simplex, as in HTT Proposition 1.1.2.2. -/
@[expose] def HasUniqueInnerHornFillers (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i → i < Fin.last n →
    ∀ h : (Λ[n, i] : SSet.{u}) ⟶ X, ∃! s : Δ[n] ⟶ X, Λ[n, i].ι ≫ s = h

private theorem postcompose_horn_bijective {X Y : SSet.{u}} (f : X ⟶ Y)
    {n : ℕ} (i : Fin (n + 3))
    (faces : Function.Bijective (fun s : (Δ[n + 1] : SSet.{u}) ⟶ X ↦ s ≫ f))
    (overlaps : Function.Injective (fun s : (Δ[n] : SSet.{u}) ⟶ X ↦ s ≫ f)) :
    Function.Bijective (fun h : (Λ[n + 2, i] : SSet.{u}) ⟶ X ↦ h ≫ f) := by
  constructor
  · intro h h' eq
    apply SSet.horn.hom_ext'
    intro j hj
    apply faces.injective
    simp only [Category.assoc, eq]
  · intro h
    let preimage (j : Fin (n + 3)) (hj : j ≠ i) :=
      (faces.surjective (SSet.horn.ι i j hj ≫ h)).choose
    have maps_to (j : Fin (n + 3)) (hj : j ≠ i) :
        preimage j hj ≫ f = SSet.horn.ι i j hj ≫ h :=
      (faces.surjective (SSet.horn.ι i j hj ≫ h)).choose_spec
    have compatible : SSet.horn.IsCompatible (i := i) preimage := by
      rw [SSet.horn.isCompatible_iff]
      intro j k hj hk hjk
      apply overlaps
      simp only [Category.assoc, maps_to]
      exact (SSet.horn.IsCompatible.of_hom h).δ_pred_comp j k hj hk hjk
    refine ⟨compatible.desc, ?_⟩
    apply SSet.horn.hom_ext'
    intro j hj
    rw [← Category.assoc, compatible.ι_desc, maps_to]

private theorem postcompose_simplex_bijective_of_horn {X Y : SSet.{u}} (f : X ⟶ Y)
    (hX : HasUniqueInnerHornFillers X) (hY : HasUniqueInnerHornFillers Y) {n : ℕ}
    (horn : Function.Bijective (fun h : (Λ[n + 2, 1] : SSet.{u}) ⟶ X ↦ h ≫ f)) :
    Function.Bijective (fun s : (Δ[n + 2] : SSet.{u}) ⟶ X ↦ s ≫ f) := by
  have positive : (0 : Fin (n + 3)) < 1 := by simp
  have inner : (1 : Fin (n + 3)) < Fin.last (n + 2) := by
    simp only [Fin.lt_def, Fin.val_one, Fin.val_last]
    omega
  constructor
  · intro s t eq
    have sameHorn : Λ[n + 2, 1].ι ≫ s = Λ[n + 2, 1].ι ≫ t :=
      horn.injective (by simpa only [Category.assoc] using
        (congrArg (fun q : (Δ[n + 2] : SSet.{u}) ⟶ Y ↦ Λ[n + 2, 1].ι ≫ q) eq))
    exact (hX (n + 2) 1 positive inner _).unique rfl sameHorn.symm
  · intro t
    obtain ⟨h, hh⟩ := horn.surjective (Λ[n + 2, 1].ι ≫ t)
    obtain ⟨s, hs, _⟩ := hX (n + 2) 1 positive inner h
    refine ⟨s, (hY (n + 2) 1 positive inner _).unique ?_ rfl⟩
    rw [← Category.assoc, hs]
    exact hh

private theorem postcompose_simplex_bijective_iff {X Y : SSet.{u}} (f : X ⟶ Y)
    (n : ℕ) : Function.Bijective (fun s : (Δ[n] : SSet.{u}) ⟶ X ↦ s ≫ f) ↔
      Function.Bijective (f.app (op ⦋n⦌)) := by
  rw [← Equiv.comp_bijective _ SSet.yonedaEquiv, ← Equiv.bijective_comp SSet.yonedaEquiv]
  rfl

/-- A simplicial map between simplicial sets with unique inner horn fillers
is an isomorphism when it is bijective on vertices and edges. -/
theorem isIso_of_bijective_vertices_edges_of_uniqueInnerHornFillers {X Y : SSet.{u}}
    (f : X ⟶ Y) (hX : HasUniqueInnerHornFillers X) (hY : HasUniqueInnerHornFillers Y)
    (vertices : Function.Bijective (f.app (op ⦋0⦌)))
    (edges : Function.Bijective (f.app (op ⦋1⦌))) : IsIso f := by
  have bijective (n : ℕ) :
      Function.Bijective (fun s : (Δ[n] : SSet.{u}) ⟶ X ↦ s ≫ f) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact (postcompose_simplex_bijective_iff f 0).2 vertices
      | 1 => exact (postcompose_simplex_bijective_iff f 1).2 edges
      | n + 2 =>
        exact postcompose_simplex_bijective_of_horn f hX hY
          (postcompose_horn_bijective f 1 (ih (n + 1) (by omega))
            (ih n (by omega)).injective)
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    exact (CategoryTheory.isIso_iff_bijective _).2 ((postcompose_simplex_bijective_iff f n).1 (bijective n))

end HigherToposTheory
