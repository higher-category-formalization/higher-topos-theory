module

import HigherToposTheory.Chapter6.OrdinaryEffectiveEpimorphisms
import HigherToposTheory.Chapter6.EffectiveRelationsInSets

/-!
Regression for coequalizer transport between actual kernel-pair presentations.
The parity quotient identifies 0 and 2 but not their two projections. Swap
the projections in the donor kernel pair and descend a moving map to Fin 2.
-/

open CategoryTheory HigherToposTheory Limits

namespace HigherToposTheory.Examples.KernelPairCoforkTransport

noncomputable section

private def parity : Fin 4 ⟶ Fin 2 :=
  TypeCat.ofHom fun x ↦ ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩

private theorem effectiveEpi_parity : EffectiveEpi parity := by
  apply (effectiveEpi_iff_surjective_types parity).2
  intro x
  refine ⟨⟨x.val, Nat.lt_trans x.isLt (by decide)⟩, Fin.ext ?_⟩
  exact Nat.mod_eq_of_lt x.isLt

private theorem parityKernelPair :
    IsKernelPair parity (pullback.fst parity parity) (pullback.snd parity parity) :=
  IsKernelPair.of_hasPullback parity

theorem kernelPair_legs_distinct :
    pullback.fst parity parity ≠ pullback.snd parity parity := by
  intro h
  let a : PUnit ⟶ Fin 4 := TypeCat.ofHom fun _ ↦ 0
  let b : PUnit ⟶ Fin 4 := TypeCat.ofHom fun _ ↦ 2
  have w : a ≫ parity = b ≫ parity := by
    ext x
    change (0 : ℕ) % 2 = 2 % 2
    decide
  have e := congrArg
    (fun k ↦ parityKernelPair.lift a b w ≫ k) h
  rw [parityKernelPair.lift_fst, parityKernelPair.lift_snd] at e
  have bad := ConcreteCategory.congr_hom e PUnit.unit
  change (0 : Fin 4) = 2 at bad
  exact (by decide : (0 : Fin 4) ≠ 2) bad

private def swap : Fin 2 ⟶ Fin 2 :=
  TypeCat.ofHom fun x ↦ if x = 0 then 1 else 0

theorem swap_ne_id : swap ≠ 𝟙 (Fin 2) := by
  intro h
  have e := ConcreteCategory.congr_hom h (0 : Fin 2)
  change (1 : Fin 2) = 0 at e
  exact (by decide : (1 : Fin 2) ≠ 0) e

def transported : IsColimit (Cofork.ofπ parity parityKernelPair.w) := by
  let hq := parityKernelPair.flip
  letI : EffectiveEpi parity := effectiveEpi_parity
  have hc := isColimitCoforkOfEffectiveEpi parity _ hq.isLimit
  exact Classical.choice ((nonempty_isColimit_cofork_iff_precomp parityKernelPair.w).2
    ((exists_homEffectiveEquivalenceRelation_iff_precomp parityKernelPair).1
      ⟨_, _, _, hq.w, isHomEquivalenceRelation_of_isKernelPair hq, hq, ⟨hc⟩⟩))

private theorem swap_coequalizes :
    pullback.fst parity parity ≫ (parity ≫ swap) =
      pullback.snd parity parity ≫ (parity ≫ swap) := by
  simpa only [Category.assoc] using
    congrArg (fun z ↦ z ≫ swap) parityKernelPair.w

theorem transported_desc_swap :
    Cofork.IsColimit.desc transported (parity ≫ swap) swap_coequalizes = swap := by
  apply Cofork.IsColimit.hom_ext transported
  exact Cofork.IsColimit.π_desc' transported _ _

end

end HigherToposTheory.Examples.KernelPairCoforkTransport
