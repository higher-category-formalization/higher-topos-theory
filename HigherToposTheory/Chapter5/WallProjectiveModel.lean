module

public import HigherToposTheory.Chapter4.HomotopyIdempotentTelescope
public import HigherToposTheory.Chapter5.SimplicialCoveringHomology

import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# Projective models of homotopy-dominated covering chain complexes

The covering chain complex is indexed by the natural numbers. Extend it by zero
in negative degrees to use the bounded homotopy-idempotent splitting theorem for
integer-indexed complexes, then restrict the splitting back to the natural numbers.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace HigherToposTheory

private def wallNatToInt : ComplexShape.Embedding (ComplexShape.down ℕ) (ComplexShape.down ℤ) where
  f i := i
  injective_f := Int.ofNat_injective
  rel {i j} h := by
    change j + 1 = i at h
    change (j : ℤ) + 1 = (i : ℤ)
    exact_mod_cast h

private instance : wallNatToInt.IsRelIff where
  rel' i j h := by
    change (j : ℤ) + 1 = (i : ℤ) at h
    change j + 1 = i
    exact_mod_cast h

private instance : wallNatToInt.IsTruncLE where
  mem_prev {i j} h := by
    refine ⟨j + 1, ?_⟩
    change (j : ℤ) + 1 = i at h
    change ((j + 1 : ℕ) : ℤ) = i
    exact_mod_cast h

private def wallEquivOfSplitting {R : Type u} [Ring R]
    {C D P : ChainComplex (ModuleCat.{u} R) ℤ}
    (a : C ⟶ D) (b : D ⟶ C) (h : Homotopy (a ≫ b) (𝟙 C))
    (r : D ⟶ P) (s : P ⟶ D) (he : Homotopy (r ≫ s) (b ≫ a))
    (hs : Homotopy (s ≫ r) (𝟙 P)) : HomotopyEquiv C P where
  hom := a ≫ r
  inv := s ≫ b
  homotopyHomInvId := by
    have h₁ : Homotopy ((a ≫ r) ≫ (s ≫ b)) ((a ≫ b) ≫ (a ≫ b)) := by
      simpa only [Category.assoc] using (he.compLeft a).compRight b
    have h₂ : Homotopy ((a ≫ b) ≫ (a ≫ b)) (a ≫ b) := by
      simpa only [Category.id_comp] using h.compRight (a ≫ b)
    exact h₁.trans (h₂.trans h)
  homotopyInvHomId := by
    have h₁ : Homotopy ((s ≫ b) ≫ (a ≫ r)) ((s ≫ r) ≫ (s ≫ r)) := by
      simpa only [Category.assoc] using (he.symm.compLeft s).compRight r
    have h₂ : Homotopy ((s ≫ r) ≫ (s ≫ r)) (s ≫ r) := by
      simpa only [Category.id_comp] using hs.compRight (s ≫ r)
    exact h₁.trans (h₂.trans hs)

/-- A nonnegative chain complex homotopy dominated by a finite projective
complex supported through degree `N` has a finite projective model supported
through degree `N + 1`, with an actual chain homotopy equivalence. -/
theorem exists_finite_projective_model_of_homotopy_domination
    {R : Type u} [Ring R] {C D : ChainComplex (ModuleCat.{u} R) ℕ}
    (N : ℕ) (a : C ⟶ D) (b : D ⟶ C) (h : Homotopy (a ≫ b) (𝟙 C))
    (hbound : ∀ i > N, Subsingleton (D.X i))
    (hfinite : ∀ i, Module.Finite R (D.X i))
    (hproj : ∀ i, Module.Projective R (D.X i)) :
    ∃ P : ChainComplex (ModuleCat.{u} R) ℕ, Nonempty (HomotopyEquiv C P) ∧
      (∀ i, Module.Finite R (P.X i)) ∧ (∀ i, Module.Projective R (P.X i)) ∧
      (∀ i > N + 1, Subsingleton (P.X i)) := by
  let E := wallNatToInt.extendFunctor (ModuleCat R)
  let D' := E.obj D
  have hD' : FiniteDominationCancellation.Supported D' 0 (N : ℤ) := by
    intro j hj
    by_cases hmem : ∃ i : ℕ, wallNatToInt.f i = j
    · obtain ⟨i, rfl⟩ := hmem
      have hi : N < i := by
        change (i : ℤ) < 0 ∨ (N : ℤ) < (i : ℤ) at hj
        omega
      let := hbound i hi
      exact (ModuleCat.isZero_of_subsingleton (D.X i)).of_iso
        (D.extendXIso wallNatToInt rfl)
    · exact D.isZero_extend_X wallNatToInt j (by simpa using hmem)
  have hD'Fin (j : ℤ) : Module.Finite R (D'.X j) := by
    by_cases hmem : ∃ i : ℕ, wallNatToInt.f i = j
    · obtain ⟨i, rfl⟩ := hmem
      let := hfinite i
      exact Module.Finite.equiv (D.extendXIso wallNatToInt rfl).toLinearEquiv.symm
    · exact FiniteDominationCancellation.finite_of_isZero
        (D.isZero_extend_X wallNatToInt j (by simpa using hmem))
  have hD'Proj (j : ℤ) : Module.Projective R (D'.X j) := by
    by_cases hmem : ∃ i : ℕ, wallNatToInt.f i = j
    · obtain ⟨i, rfl⟩ := hmem
      let := hproj i
      exact Module.Projective.of_equiv (D.extendXIso wallNatToInt rfl).toLinearEquiv.symm
    · exact FiniteDominationCancellation.projective_of_isZero
        (D.isZero_extend_X wallNatToInt j (by simpa using hmem))
  let a' := E.map a
  let b' := E.map b
  have h' : Homotopy (a' ≫ b') (𝟙 (E.obj C)) := by
    change Homotopy (extendMap a wallNatToInt ≫ extendMap b wallNatToInt)
      (𝟙 (C.extend wallNatToInt))
    rw [← extendMap_comp, ← extendMap_id]
    exact h.extend wallNatToInt
  have he : Homotopy ((b' ≫ a') ≫ (b' ≫ a')) (b' ≫ a') := by
    simpa only [Category.assoc, Category.id_comp] using (h'.compLeft b').compRight a'
  let S := HomotopyIdempotentTelescope.finiteSplitOfHomotopyIdempotent hD' hD'Fin hD'Proj
    (b' ≫ a') he
  let P := S.obj.restriction wallNatToInt
  let := (show S.obj.IsStrictlySupported wallNatToInt from ⟨fun j hj =>
    S.support j (Or.inl (by
      by_contra hn
      exact hj j.toNat (Int.toNat_of_nonneg (by omega))))⟩)
  let e' := (wallEquivOfSplitting a' b' h' S.retractMap S.includeMap
    S.originalHomotopy S.splitHomotopy).trans
      (HomotopyEquiv.ofIso (asIso (S.obj.πStupidTrunc wallNatToInt)))
  let fullyFaithful := wallNatToInt.fullyFaithfulExtendFunctor (ModuleCat R)
  let f : C ⟶ P := fullyFaithful.preimage e'.hom
  have hf : extendMap f wallNatToInt = e'.hom := fullyFaithful.map_preimage _
  have hf' := (homotopyEquivalences_extendMap_iff f wallNatToInt).mp
    (hf.symm ▸ e'.homotopyEquivalences_hom)
  obtain ⟨e, _⟩ := hf'
  refine ⟨P, ⟨e⟩, ?_, ?_, ?_⟩
  · intro i
    exact S.termFinite (wallNatToInt.f i)
  · intro i
    exact S.termProjective (wallNatToInt.f i)
  · intro i hi
    refine ModuleCat.subsingleton_of_isZero (S.support (wallNatToInt.f i) (Or.inr ?_))
    change (N : ℤ) + 1 < (i : ℤ)
    omega

/-- A chain homotopy domination of the actual covering chains by the normalized
chains of a finite simplicial cover yields a bounded finite projective model.
The map to the original covering chains is the forward homotopy equivalence. -/
theorem exists_projective_cover_model_of_homotopy_domination
    {G : Type u} [Group G] {X K : SSet.{u}} [K.Finite]
    (α : X ⟶ BG G) (β : K ⟶ BG G)
    (a : coverChainComplex α ⟶ coverNormalizedChainComplex β)
    (b : coverNormalizedChainComplex β ⟶ coverChainComplex α)
    (h : Homotopy (a ≫ b) (𝟙 (coverChainComplex α))) :
    ∃ (P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ) (N : ℕ),
      Nonempty (HomotopyEquiv P (coverChainComplex α)) ∧
      (∀ n, Module.Finite (MonoidAlgebra ℤ G) (P.X n)) ∧
      (∀ n, Module.Projective (MonoidAlgebra ℤ G) (P.X n)) ∧
      (∀ n ≥ N, Subsingleton (P.X n)) := by
  obtain ⟨d, hd⟩ := SSet.hasDimensionLT_of_finite (X := K)
  let := hd
  obtain ⟨P, ⟨e⟩, hfin, hproj, hbound⟩ :=
    exists_finite_projective_model_of_homotopy_domination d a b h
      (fun n hn => coverNormalizedChainComplex_subsingleton_of_hasDimensionLT β d n hn.le)
      (fun _ => inferInstance) (fun _ => inferInstance)
  exact ⟨P, d + 2, ⟨e.symm⟩, hfin, hproj, fun n hn => hbound n (by omega)⟩

end HigherToposTheory
