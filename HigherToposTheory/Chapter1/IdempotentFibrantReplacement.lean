module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Fibrant replacement of a strict idempotent

A compatible replacement for the walking idempotent in the setting of
[HTT Remark 1.2.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=56).
The construction uses finite limits and colimits and the model category
factorization axioms.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace HigherToposTheory

/-- A strict idempotent extends along a trivial cofibration into a fibrant object
of the same model category. The target is also cofibrant if the source is cofibrant. -/
theorem exists_idempotent_fibrantReplacement {C : Type*} [Category* C] [ModelCategory C]
    {X : C} (e : X ⟶ X) (he : e ≫ e = e) :
    ∃ (Y : C) (i : X ⟶ Y) (e' : Y ⟶ Y),
      trivialCofibrations C i ∧ IsFibrant Y ∧ (IsCofibrant X → IsCofibrant Y) ∧
        e' ≫ e' = e' ∧ e ≫ i = i ≫ e' := by
  let : IsIdempotentComplete C :=
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent C).2
      (fun _ _ _ ↦ inferInstance)
  obtain ⟨S, s, r, hsr, hre⟩ := IsIdempotentComplete.idempotents_split X e he
  let Sfib := factorizationData (trivialCofibrations C) (fibrations C) (terminal.from S)
  have : IsFibrant Sfib.Z := by
    rw [isFibrant_iff, Subsingleton.elim (terminal.from Sfib.Z) Sfib.p]
    infer_instance
  -- Push out the replacement of the retract object along its section.
  let q : pushout s Sfib.i ⟶ Sfib.Z :=
    pushout.desc (r ≫ Sfib.i) (𝟙 _) (by rw [← Category.assoc, hsr, Category.id_comp,
      Category.comp_id])
  let Xfib := factorizationData (trivialCofibrations C) (fibrations C) q
  let sf : Sfib.Z ⟶ Xfib.Z := pushout.inr s Sfib.i ≫ Xfib.i
  have hs : sf ≫ Xfib.p = 𝟙 _ := by
    simp only [sf, Category.assoc, Xfib.fac]
    exact pushout.inr_desc _ _ _
  let i : X ⟶ Xfib.Z := pushout.inl s Sfib.i ≫ Xfib.i
  refine ⟨Xfib.Z, i, Xfib.p ≫ sf, mem_trivialCofibrations i,
    isFibrant_of_fibration Xfib.p, ?_, ?_, ?_⟩
  · intro hX
    exact isCofibrant_of_cofibration i
  · rw [Category.assoc, ← Category.assoc sf, hs, Category.id_comp]
  · calc
      e ≫ i = r ≫ (s ≫ pushout.inl s Sfib.i) ≫ Xfib.i := by
        simp only [i, ← hre, Category.assoc]
      _ = (r ≫ Sfib.i) ≫ sf := by
        rw [pushout.condition]
        simp only [sf, Category.assoc]
      _ = (pushout.inl s Sfib.i ≫ q) ≫ sf := by simp only [q, pushout.inl_desc]
      _ = i ≫ Xfib.p ≫ sf := by simp only [i, ← Xfib.fac, Category.assoc]

end HigherToposTheory
