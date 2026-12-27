module

import HigherToposTheory.Chapter7.AcyclicFiberHomology

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

-- Nontrivial caller 1: importing only `AcyclicFiberHomology` suffices to deduce degreewise
-- homology isomorphisms `IsIso (SSet.homologyMap p M n)` for any Kan fibration with `M`-acyclic
-- strict vertex fibers over any ring `S`.
example {S : Type u} [Ring S] (M : ModuleCat.{u} S)
    {E B : SSet.{u}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p]
    (hfib : ∀ b : (Δ[0] : SSet.{u}) ⟶ B, QuasiIso (SSet.chainComplexMap (pullback.snd p b) M))
    (n : ℕ) :
    IsIso (SSet.homologyMap p M n) := by
  have : QuasiIso (SSet.chainComplexMap p M) :=
    quasiIso_chainComplexMap_of_kanFibration_acyclicFibers M p hfib
  exact (quasiIsoAt_iff_isIso_homologyMap (SSet.chainComplexMap p M) n).1 inferInstance

-- Nontrivial caller 2: base-changing a right fibration with `R`-acyclic strict vertex fibers along
-- an arbitrary map `g : B' ⟶ B` preserves the acyclic-fiber hypothesis via pullback pasting and
-- yields `QuasiIso` on the pulled-back projection `pullback.snd p g`.
example {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] [AB4OfSize.{u} C]
    [HasFilteredColimitsOfSize.{0, 0} C] [AB5OfSize.{0, 0} C] (R : C)
    {E B B' : SSet.{u}} (p : E ⟶ B) (hp : rightFibrations p) (g : B' ⟶ B)
    (hfib : ∀ b : (Δ[0] : SSet.{u}) ⟶ B, QuasiIso (SSet.chainComplexMap (pullback.snd p b) R)) :
    QuasiIso (SSet.chainComplexMap (pullback.snd p g) R) := by
  have hpg : rightFibrations (pullback.snd p g) := rightFibrations.pullback_snd p g hp
  refine quasiIso_chainComplexMap_of_rightFibration_acyclicFibers R (pullback.snd p g) hpg fun b ↦ ?_
  have hpaste : IsPullback (pullback.fst (pullback.snd p g) b ≫ pullback.fst p g)
      (pullback.snd (pullback.snd p g) b) p (b ≫ g) :=
    (IsPullback.of_hasPullback (pullback.snd p g) b).paste_horiz (IsPullback.of_hasPullback p g)
  let e : pullback (pullback.snd p g) b ≅ pullback p (b ≫ g) := hpaste.isoPullback
  have he : e.hom ≫ pullback.snd p (b ≫ g) = pullback.snd (pullback.snd p g) b :=
    hpaste.isoPullback_hom_snd
  have : IsIso (SSet.chainComplexMap e.hom R) :=
    inferInstanceAs (IsIso (((SSet.chainComplexFunctor C).obj R).map e.hom))
  have : QuasiIso (SSet.chainComplexMap e.hom R) := inferInstance
  have := hfib (b ≫ g)
  rw [← he]
  change QuasiIso (((SSet.chainComplexFunctor C).obj R).map (e.hom ≫ pullback.snd p (b ≫ g)))
  rw [Functor.map_comp]
  exact quasiIso_comp (SSet.chainComplexMap e.hom R) (SSet.chainComplexMap (pullback.snd p (b ≫ g)) R)
