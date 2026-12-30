module

import all HigherToposTheory.Chapter5.PresentableCorepresentability.RankSuppliers
import all HigherToposTheory.Chapter5.IdempotentCompleteSlices
import HigherToposTheory.Chapter4.EffectiveIdempotents
import HigherToposTheory.Chapter5.SimpsonPresentability

/-!
# Splitting in the compact left fibration
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.PresentableCorepresentability

noncomputable section

private theorem idem_isKappaSmall {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 < κ) :
    HasCardinalLT (Idem : SSet.{v}).N κ := by
  have hNat : HasCardinalLT ℕ κ := by simpa [HasCardinalLT] using hκ
  apply hNat.of_injective (fun a : (Idem : SSet.{v}).N ↦ a.dim)
  intro a b h
  obtain ⟨n, a, rfl⟩ := a.mk_surjective
  obtain ⟨m, b, rfl⟩ := b.mk_surjective
  change n = m at h
  subst m
  have eq : a = b := Subtype.ext ((existsUnique_idem_nonDegenerate n).unique a.property b.property)
  subst b
  rfl

private theorem exists_split_idempotent_in_compactSlice
    {C E : SSet.{u+1}} [C.Quasicategory] {p : E ⟶ C} (hp : leftFibrations p)
    (hC : IsPresentableQuasicategory.{u,u+1} C)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ)
    (d : (Idem : SSet.{u+1}) ⟶ presentableCompactSlice p κ) :
    ∃ e : IdemPlus.{u+1} ⟶ presentableCompactSlice p κ, idemToIdemPlus ≫ e = d := by
  let A := presentableCompactSubcategory C κ
  let σ := pullback.snd p A.ι
  have hσ : leftFibrations σ :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  have hA : IsKappaClosed A.toSSet κ := by
    change IsKappaClosed (presentableCompactSubcategory C κ).toSSet κ
    rw [← smallKappaCompactObjects_eq_presentableCompactSubcategory hC hκ]
    exact ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, 0} C).1
      hC).hasColimitsInAllCompactSubcategories.2 κ hκ
  let : A.toSSet.Quasicategory := hA.quasicategory
  obtain ⟨q, hq, hcol⟩ := hA.exists_colimitDiagram (idem_isKappaSmall hκ₀) (d ≫ σ)
  obtain ⟨r, hr⟩ := (idempotent_extends_iff_hasColimit (d ≫ σ)).2 ⟨q, hq, hcol⟩
  have sq : CommSq d idemToIdemPlus σ r := ⟨hr.symm⟩
  let : HasLiftingProperty idemToIdemPlus σ :=
    idemToIdemPlus_leftAnodyne σ ((isLeftFibration_iff_leftFibrations _).2 hσ)
  exact ⟨sq.lift, sq.fac_left⟩

end
end HigherToposTheory.PresentableCorepresentability
