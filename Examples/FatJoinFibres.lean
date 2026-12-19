import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import HigherToposTheory.Chapter4.FatJoinFibres

/-!
Examples for the fat join over `Δ¹`: HTT Definition 4.2.1.1, the remark after it and the
paragraph on p. 240 (hub issue #2612).

* The fibre of `Δ⁰ ⋄ Δ⁰ ⟶ Δ¹` over either vertex is a point.
* The fibre of `X ⋄ ∅ ⟶ Δ¹` over `1` is empty, for every `X`.
* Homotopy pushouts: in the first gluing of `Δ⁰ ⋄ Δ⁰`, replace the corner `Δ⁰` by the nerve
  `J` of the walking isomorphism, attached at a vertex. Gluing the cylinder edge to `J` there
  gives a simplicial set that maps to the actual gluing by a categorical equivalence.
* Uniqueness on the cylinder: a map `X × Y × Δ¹ ⟶ X ⋆ Y` that is `X ⟶ X ⋆ Y` at time `0` and
  `Y ⟶ X ⋆ Y` at time `1` is `fatJoinCylinderComparison X Y`. It extends over `X ⋄ Y`, and the
  extension is the comparison. No condition over `Δ¹` is needed.
* Invariance with the printed hypotheses: for the nerve `J` of the walking isomorphism, the
  maps `J ⟶ Δ⁰` and `Δ⁰ ⟶ J` are categorical equivalences in the sense of Definition 1.1.5.14
  (HTT Remark 2.3.4.6), so `J ⋄ Δ⁰ ⟶ Δ⁰ ⋄ J` is one too.
-/

open CategoryTheory Limits MonoidalCategory SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace FatJoinFibresTests

noncomputable section

-- The fibre of `Δ⁰ ⋄ Δ⁰` over `0` is a point.
example : IsTerminal
    (pullback (fatJoinProjection (Δ[0] : SSet.{u}) Δ[0]) (stdSimplex.δ (1 : Fin 2))) :=
  stdSimplex.isTerminalObj₀.ofIso
    (isPullback_fatJoinInl_projection (Δ[0] : SSet.{u}) Δ[0]).isoPullback

-- The fibre of `Δ⁰ ⋄ Δ⁰` over `1` is a point.
example : IsTerminal
    (pullback (fatJoinProjection (Δ[0] : SSet.{u}) Δ[0]) (stdSimplex.δ (0 : Fin 2))) :=
  stdSimplex.isTerminalObj₀.ofIso
    (isPullback_fatJoinInr_projection (Δ[0] : SSet.{u}) Δ[0]).isoPullback

-- With an empty second factor, nothing lies over `1`.
example (X : SSet.{u}) : IsInitial
    (pullback (fatJoinProjection X (⊥_ SSet.{u})) (stdSimplex.δ (0 : Fin 2))) :=
  initialIsInitial.ofIso (isPullback_fatJoinInr_projection X _).isoPullback

-- A replacement of the first gluing of `Δ⁰ ⋄ Δ⁰` that is not an isomorphism: the leg
-- `Δ⁰ × Δ⁰ ⟶ Δ⁰` factors through the vertex `0` of `J`, and `J ⟶ Δ⁰` is a categorical
-- equivalence (HTT Remark 2.3.4.6).
example : SSet.categoricalEquivalences
    (pushout.map SSet.ι₀ (SSet.const (nerveEquiv.symm WalkingIso.zero)) SSet.ι₀
      (fst (Δ[0] : SSet.{u}) Δ[0]) (𝟙 _) (stdSimplex.isTerminalObj₀.from (nerve WalkingIso.{u}))
      (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (stdSimplex.isTerminalObj₀.hom_ext _ _)) :=
  categoricalEquivalences_pushout_map_fatJoinLower_of_factorization _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (categoricalEquivalences_nerve_of_unique (E := WalkingIso.{u}) .zero).1

-- Uniqueness on the cylinder. A cylinder map with the two end conditions extends to `X ⋄ Y` by
-- the identity on `X` and on `Y`; the extension is the comparison, so the cylinder map is the
-- cylinder comparison. In particular it lies over `Δ¹`.
example {X Y : SSet.{u}} (c : (X ⊗ Y) ⊗ Δ[1] ⟶ simplicialJoin X Y)
    (h₀ : SSet.ι₀ ≫ c = fst X Y ≫ simplicialJoinInl X Y)
    (h₁ : SSet.ι₁ ≫ c = snd X Y ≫ simplicialJoinInr X Y) :
    c = fatJoinCylinderComparison X Y := by
  have h := congrArg (fatJoinCylinder X Y ≫ ·)
    (eq_fatJoinComparison_of_inl_inr (fatJoin.inl_desc _ _ _ h₀ h₁) (fatJoin.inr_desc _ _ _ h₀ h₁))
  simpa only [fatJoin.cylinder_desc, fatJoinCylinder_comparison] using h

-- Invariance with the printed hypotheses, for the two equivalences of HTT Remark 2.3.4.6
-- between the nerve of the walking isomorphism and a point.
example : SimplicialMap.IsCategoricalEquivalence
    (fatJoin.map (stdSimplex.isTerminalObj₀.from (nerve WalkingIso.{u}))
      (SSet.const (nerveEquiv.symm WalkingIso.zero) : Δ[0] ⟶ nerve WalkingIso.{u})) :=
  isCategoricalEquivalence_fatJoin_map_of_isCategoricalEquivalence
    (isCategoricalEquivalence_nerve_of_unique (E := WalkingIso.{u}) .zero).1
    (isCategoricalEquivalence_nerve_of_unique (E := WalkingIso.{u}) .zero).2

end

end FatJoinFibresTests
