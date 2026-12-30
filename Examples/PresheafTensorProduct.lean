module

import HigherToposTheory.Chapter5.PresheafTensorProduct
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.PresentablePosets

/-!
# Presheaf tensor products on the walking arrow

* The bivariant Yoneda extension for `A = B = Δ[1]` with a cocomplete target that is not a
  presheaf ∞-category: the nerve `N(Bool)` of the two-element complete lattice.
* `P(Δ[1] × Δ[2])` is a universal recipient of separately colimit-preserving bifunctors out of
  `P(Δ[1]) × P(Δ[2])`, tested against the same non-presheaf target.
* Precomposition with the universal bifunctor `T` sends the identity of `P(Δ[1] × Δ[2])` to `T`,
  and `T` restricts along the two Yoneda maps to the Yoneda map of the product up to homotopy.

## Why the target is not a presheaf ∞-category

Not every colimit-preserving functor category qualifies. For example, `Fun^L(P(Δ¹), P(Δ⁰))` is a
presheaf ∞-category in disguise. Since `P(Δ⁰) ≃ 𝒮`, HTT 5.1.5.6 identifies it with
`Fun(Δ¹, 𝒮) ≃ P((Δ¹)ᵒᵖ)`.

The target here is `N(Bool)`, where `Bool` is ordered by `false ≤ true`. It admits small colimits
because every subset of `Bool` has a least upper bound. Every mapping space in `N(Bool)` is empty
or contractible, and it has two inequivalent objects. Now consider `P(C)` for a small
∞-category `C`:

* If `C` is empty, then `P(C)` is equivalent to `Δ⁰`, which has only one object up to
  equivalence.
* If `C` is nonempty, the terminal presheaf `*` has two maps into the coproduct `* ⊔ *`, namely
  the two coproduct inclusions. They are not homotopic: evaluating at an object of `C` gives the
  two distinct inclusions of a point into a two-point space. So the mapping space
  `Map(*, * ⊔ *)` is neither empty nor contractible.

Either way, `P(C)` is not equivalent to `N(Bool)`. This argument is on paper and is not checked
in Lean. The Lean examples only use that `N(Bool)` is a quasicategory admitting small colimits.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.ColimitPreservingBifunctors
open HigherToposTheory.PresheafTensorProduct
open scoped Simplicial

namespace HigherToposTheoryExamples.PresheafTensorProduct

noncomputable section

/-- A cocomplete target that is not a presheaf ∞-category: the nerve of the two-element complete
lattice `Bool`. -/
private abbrev target : SSet.{1} := nerve (ULift.{1} Bool)

private theorem target_admitsSmallColimits : PresheafAmbient.AdmitsSmallColimits.{0} target :=
  ((isPresentableQuasicategory_nerve_ulift_iff_isLUB (A := Bool)).2
    (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)).2

/-- Separately colimit-preserving bifunctors `P(Δ¹) × P(Δ¹) ⟶ N(Bool)` are equivalent, by
restriction along the two Yoneda maps, to functors `Δ¹ × Δ¹ ⟶ N(Bool)`. -/
example : categoricalEquivalences (bifunctorRestriction.{0, 0} Δ[1] Δ[1] target) :=
  categoricalEquivalences_bifunctorRestriction.{0, 0} Δ[1] Δ[1] target_admitsSmallColimits

/-- `P(Δ¹ × Δ²)` represents separately colimit-preserving bifunctors out of `P(Δ¹) × P(Δ²)`, tested
on the non-presheaf target `N(Bool)` and on `P(Δ⁰)`. -/
example : ∃ (T : PresheafAmbient.presheaves.{0, 0} Δ[1] ⊗ PresheafAmbient.presheaves.{0, 0} Δ[2] ⟶
      PresheafAmbient.presheaves.{0, 0} (Δ[1] ⊗ Δ[2]))
    (hT : PreservesSmallColimitsSeparately.{0, 1} T),
    categoricalEquivalences (tensorPrecomp.{0, 0} hT target) ∧
      categoricalEquivalences (tensorPrecomp.{0, 0} hT (PresheafAmbient.presheaves.{0, 0} Δ[0])) := by
  obtain ⟨T, hT, _, hU⟩ := exists_universal_tensorBifunctor.{0, 0} Δ[1] Δ[2]
  exact ⟨T, hT, hU target_admitsSmallColimits, hU (admitsSmallColimits_presheaves.{0, 0} Δ[0])⟩

set_option backward.isDefEq.respectTransparency false in
private theorem preservesSmallColimits_id (X : SSet.{1}) :
    PresheafAmbient.PreservesSmallColimits.{0} (𝟙 X) := by
  intro K _ q hq
  rw [Category.comp_id]
  exact hq

/-- The universal bifunctor is recovered from the identity of `P(Δ¹ × Δ²)` by precomposition, and
its restriction along the two Yoneda maps is the Yoneda map of `Δ¹ × Δ²` up to homotopy. -/
example : ∃ (T : PresheafAmbient.presheaves.{0, 0} Δ[1] ⊗ PresheafAmbient.presheaves.{0, 0} Δ[2] ⟶
      PresheafAmbient.presheaves.{0, 0} (Δ[1] ⊗ Δ[2]))
    (hT : PreservesSmallColimitsSeparately.{0, 1} T),
    ((tensorPrecomp.{0, 0} hT (PresheafAmbient.presheaves.{0, 0} (Δ[1] ⊗ Δ[2]))).app (op ⦋0⦌)
        ⟨functionSpaceVertexEquiv _ _ (𝟙 _),
          (functionSpaceVertexEquiv_mem_funL _).2 (preservesSmallColimits_id _)⟩).val =
        functionSpaceVertexEquiv _ _ T ∧
      AreHomotopic
        ((PresheafAmbient.yoneda.{0, 0} Δ[1] ⊗ₘ PresheafAmbient.yoneda.{0, 0} Δ[2]) ≫ T)
        (tensorYoneda.{0, 0} Δ[1] Δ[2]) := by
  obtain ⟨T, hT, hTy, _⟩ := exists_universal_tensorBifunctor.{0, 0} Δ[1] Δ[2]
  refine ⟨T, hT, ?_, hTy⟩
  rw [tensorPrecomp_vertex hT _ (preservesSmallColimits_id _), Category.comp_id]

end

end HigherToposTheoryExamples.PresheafTensorProduct
