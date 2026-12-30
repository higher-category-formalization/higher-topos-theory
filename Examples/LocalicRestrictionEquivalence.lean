module

import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter6.LocalicLeftRestrictionInputs
import HigherToposTheory.Chapter6.SheafPushforwardCriterion
import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits

/-!
# Examples for HTT Lemma 6.4.5.5

1. **`n = 1` on nerves of ordinary categories.** For a small category `E` with finite limits and
   the ∞-topos `𝒫(D)` of presheaves on any small ∞-category `D`, restriction
   `Fun_*(𝒫(D), 𝒫(N(E))) ⟶ Fun_*(τ≤0 𝒫(D), 𝒫≤0(N(E)))` is a categorical equivalence.
2. **Every finite `n` on nerves of complete lattices**, in arbitrary ambient universes `{u, v}`:
   the nerve of a small complete lattice is a `0`-category with finite limits, hence an
   `n`-category for every `n`, and Lemma 6.4.5.5 applies to it with any ∞-topos `Y`.
3. **The case `n = ∞`.** For any small ∞-category `C` with finite limits and any ∞-topos `Y`,
   restriction `Fun_*(Y, 𝒫(C)) ⟶ Fun_*(τ≤∞ Y, τ≤∞ 𝒫(C))` is a categorical equivalence; and on
   ambient function spaces it is restriction along `τ≤∞ Y ⊆ Y`.
4. **The headline for every `0 ≤ n ≤ ∞`** on nerves of complete lattices.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet MonoidalClosed
open scoped Simplicial

universe u v

namespace HigherToposTheoryExamples.LocalicRestrictionEquivalence

noncomputable section

/-- **`n = 1` on nerves of ordinary categories**, with target the ∞-topos of presheaves on a
small ∞-category `D`: restriction `Fun_*(𝒫(D), 𝒫(N(E))) ⟶ Fun_*(τ≤0 𝒫(D), 𝒫≤0(N(E)))` is a
categorical equivalence. -/
theorem nerveCategory_presheaves_restrictionEquivalence (E : Type u) [SmallCategory E]
    [HasFiniteLimits E] (D : SSet.{u}) [D.Quasicategory] :
    categoricalEquivalences (truncationRestriction
      (SheafPushforwardCriterion.isInfinityTopos_presheaves D).admitsFiniteColimits_op
      (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, u + 1} (nerve E)) 0) :=
  localicRestrictionEquivalence.{u, u + 1} 1 (nerve E) (isNCategory_one_nerve E)
    (FunctorFilteredColimits.admitsFiniteColimits_op_nerve (A := E)) _
    (SheafPushforwardCriterion.isInfinityTopos_presheaves D)

/-- **Every finite `n` on nerves of complete lattices**, in arbitrary ambient universes: for a
small complete lattice `P`, any `n : ℕ` and any ∞-topos `Y`, restriction
`Fun_*(Y, 𝒫(N(P))) ⟶ Fun_*(τ≤n-1 Y, 𝒫≤n-1(N(P)))` is a categorical equivalence. -/
theorem completeLattice_restrictionEquivalence (P : Type u) [CompleteLattice P] (n : ℕ)
    (Y : SSet.{max (u + 1) v}) (hY : IsInfinityTopos.{u, v} Y) :
    categoricalEquivalences (truncationRestriction hY.admitsFiniteColimits_op
      (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} (nerve P)) ((n : ℤ) - 1)) :=
  localicRestrictionEquivalence.{u, v} n (nerve P)
    ((isNCategory_zero_nerve P).of_le (Int.natCast_nonneg n))
    (FunctorFilteredColimits.admitsFiniteColimits_op_nerve (A := P)) Y hY

/-- **The case `n = ∞`**, from the headline: for any small ∞-category `C` with finite limits and
any ∞-topos `Y`, restriction `Fun_*(Y, 𝒫(C)) ⟶ Fun_*(τ≤∞ Y, τ≤∞ 𝒫(C))` is a categorical
equivalence, and it is restriction along `τ≤∞ Y ⊆ Y` on ambient function spaces. -/
theorem top_restrictionEquivalence (C : SSet.{u}) [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (Y : SSet.{max (u + 1) v}) (hY : IsInfinityTopos.{u, v} Y) :
    letI : Y.Quasicategory := hY.quasicategory
    categoricalEquivalences (topTruncationRestriction Y (PresheafAmbient.presheaves.{u, v} C)) ∧
      topTruncationRestriction Y (PresheafAmbient.presheaves.{u, v} C) ≫
          (geometricMorphisms _ _).ι ≫ (ihom _).map (fullSubcategory
            (PresheafAmbient.presheaves.{u, v} C) ⊤).ι =
        (geometricMorphisms Y (PresheafAmbient.presheaves.{u, v} C)).ι ≫
          (pre (fullSubcategory Y ⊤).ι).app (PresheafAmbient.presheaves.{u, v} C) :=
  letI : Y.Quasicategory := hY.quasicategory
  ⟨eNatLocalicRestrictionEquivalence.{u, v} ⊤ C hC Y hY, topTruncationRestriction_ι_map _ _⟩

/-- **The headline for every `0 ≤ n ≤ ∞`** on nerves of small complete lattices, with any
∞-topos `Y`. -/
theorem completeLattice_eNatRestrictionEquivalence (P : Type u) [CompleteLattice P] (n : ENat)
    (Y : SSet.{max (u + 1) v}) (hY : IsInfinityTopos.{u, v} Y) :
    match n with
    | (m : ℕ) => categoricalEquivalences (truncationRestriction hY.admitsFiniteColimits_op
        (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} (nerve P)) ((m : ℤ) - 1))
    | ⊤ =>
      letI : Y.Quasicategory := hY.quasicategory
      categoricalEquivalences (topTruncationRestriction Y
        (PresheafAmbient.presheaves.{u, v} (nerve P))) := by
  have hP : AdmitsFiniteColimits (nerve P).op :=
    FunctorFilteredColimits.admitsFiniteColimits_op_nerve (A := P)
  cases n with
  | top => exact eNatLocalicRestrictionEquivalence.{u, v} ⊤ (nerve P) hP Y hY
  | coe m =>
    exact eNatLocalicRestrictionEquivalence.{u, v} m (nerve P)
      ((isNCategory_zero_nerve P).of_le (Int.natCast_nonneg m)) hP Y hY

end

end HigherToposTheoryExamples.LocalicRestrictionEquivalence
