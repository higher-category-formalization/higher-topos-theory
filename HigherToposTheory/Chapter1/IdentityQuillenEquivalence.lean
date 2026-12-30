module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# The identity between two model structures with the same weak equivalences

Two model structures on one category are given as explicit terms. If they have the
same weak equivalences and every cofibration of the first is a cofibration of the
second, the identity adjunction is a Quillen equivalence from the first to the second.
The comparisons in [HTT Remark A.2.9.23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=863)
(April 2017, printed p. 845) are instances.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

universe v u

variable {C : Type u} [Category.{v} C]

/-- If two model structures on one category have the same weak equivalences and the
first has fewer cofibrations, the identity is left Quillen from the first to the
second and its left derived functor is an equivalence. -/
theorem identity_quillenEquivalence_of_cofibrations_le (M N : ModelCategory C)
    (hCof : (letI := M; cofibrations C) ≤ (letI := N; cofibrations C))
    (hWE : (letI := M; weakEquivalences C) = (letI := N; weakEquivalences C)) :
    ∃ q : @IsQuillenAdjunction C C _ _ M N _ _ Adjunction.id,
      (@IsQuillenAdjunction.leftDerived _ _ _ _ M N _ _ _ q).IsEquivalence := by
  have q : @IsQuillenAdjunction C C _ _ M N _ _ Adjunction.id :=
    @IsQuillenAdjunction.mk C C _ _ M N _ _ Adjunction.id (fun _ _ i hi ↦ hCof i hi)
      (fun _ _ i hi ↦ ⟨hCof i hi.1, hWE.le i hi.2⟩)
  refine ⟨q, (@IsQuillenAdjunction.left_isEquivalence_iff_criterion _ _ _ _ M N _ _ _ q).2 ?_⟩
  intro X Y _ _ s
  have hs : (Adjunction.id.homEquiv X Y).symm s = s := by
    rw [Adjunction.homEquiv_counit]
    exact Category.comp_id _
  rw [hs]
  have hM : (letI := M; WeakEquivalence s) ↔ (letI := M; weakEquivalences C) s :=
    letI := M; weakEquivalence_iff s
  have hN : (letI := N; WeakEquivalence s) ↔ (letI := N; weakEquivalences C) s :=
    letI := N; weakEquivalence_iff s
  rw [hM, hN, hWE]

/-- Under the same comparison, every fibration of the second model structure is a
fibration of the first. -/
theorem fibrations_le_of_cofibrations_le (M N : ModelCategory C)
    (hCof : (letI := M; cofibrations C) ≤ (letI := N; cofibrations C))
    (hWE : (letI := M; weakEquivalences C) = (letI := N; weakEquivalences C)) :
    (letI := N; fibrations C) ≤ (letI := M; fibrations C) := by
  have hM : (letI := M; (trivialCofibrations C).rlp = fibrations C) :=
    letI := M; trivialCofibrations_rlp C
  have hN : (letI := N; (trivialCofibrations C).rlp = fibrations C) :=
    letI := N; trivialCofibrations_rlp C
  rw [← hM, ← hN]
  exact antitone_rlp fun _ _ i hi ↦ ⟨hCof i hi.1, hWE.le i hi.2⟩

end HigherToposTheory
