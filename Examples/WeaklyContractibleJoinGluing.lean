module

import HigherToposTheory.Chapter2.JoyalFibrancy
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.WeaklyContractibleJoinGluing

open CategoryTheory Limits HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

universe u

/-- Two joins that agree along the middle edge extend to the triple join, with both
original maps as exact restrictions. The outer factors can be arbitrary. -/
example (A C X : SSet.{u}) [X.Quasicategory]
    (a : simplicialJoin A Δ[1] ⟶ X) (c : simplicialJoin Δ[1] C ⟶ X)
    (h : simplicialJoinInr A Δ[1] ≫ a = simplicialJoinInl Δ[1] C ≫ c) :
    ∃ f : simplicialJoin (simplicialJoin A Δ[1]) C ⟶ X,
      simplicialJoinInl (simplicialJoin A Δ[1]) C ≫ f = a ∧
        simplicialJoinBifunctor.map (simplicialJoinInr A Δ[1] ×ₘ 𝟙 C) ≫ f = c := by
  have hB : IsWeaklyContractible (Δ[1] : SSet.{u}) := isWeaklyContractible_stdSimplex _
  let i := simplicialJoinGluingMap A Δ[1] C
  let d := pushout.desc a c h
  have : Mono i := anodyneExtensions_le_monomorphisms i
    (SSet.innerAnodyneExtensions_le i (innerAnodyneExtensions_simplicialJoinGluingMap A Δ[1] C hB))
  have hi : HasLiftingProperty i (terminal.from X) :=
    (quasicategory_iff_lifts_mono_categoricalEquivalence X).1 inferInstance i
      (isCategoricalEquivalence_simplicialJoinGluingMap A Δ[1] C hB)
  let sq : CommSq d i (terminal.from X) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨f⟩ := (hi.sq_hasLift sq).exists_lift
  refine ⟨f.l, ?_, ?_⟩
  · rw [← simplicialJoinGluingMap_inl A Δ[1] C, Category.assoc, f.fac_left]
    exact pushout.inl_desc _ _ _
  · rw [← simplicialJoinGluingMap_inr A Δ[1] C, Category.assoc, f.fac_left]
    exact pushout.inr_desc _ _ _
