module

import HigherToposTheory.Chapter7.CyclicPeriodicInflation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.Coset.Card

/-! The actual periodic refinement from the cyclic group of order four to order two. -/

open CategoryTheory Rep HigherToposTheory.CyclicPeriodicRefinement

namespace HigherToposTheory.Examples.CyclicPeriodicRefinement

local notation "G" => Multiplicative (ZMod 4)
local notation "H" => Multiplicative (ZMod 2)

/-- The genuine cyclic quotient reduction. -/
def reduction : G →* H :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative

private theorem reduction_surjective : Function.Surjective reduction := by
  intro h
  obtain ⟨g, hg⟩ := ZMod.ringHom_surjective (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) h.toAdd
  exact ⟨Multiplicative.ofAdd g, hg⟩

private theorem generator : ∀ g : G, g ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 4)) := by
  intro g
  refine ⟨(g.toAdd.val : ℤ), ?_⟩
  change (g.toAdd.val : ℤ) • (1 : ZMod 4) = g.toAdd
  rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem card_kernel : Nat.card reduction.ker = 2 := by
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup reduction.ker
  have hG : Nat.card G = 4 := by
    change Nat.card (ZMod 4) = 4
    simp [Nat.card_eq_fintype_card]
  have hH : Nat.card H = 2 := by
    change Nat.card (ZMod 2) = 2
    simp [Nat.card_eq_fintype_card]
  have hq := Nat.card_congr (QuotientGroup.liftEquiv _ reduction_surjective rfl).toEquiv
  rw [hG, hq, hH] at hc
  omega

/-- The actual chain map scales the regular quotient by two in degree two,
and by four in degree four. -/
example :
    let f := periodicQuotientMap (R := ℤ) reduction reduction_surjective
      (Multiplicative.ofAdd (1 : ZMod 4)) generator
    f.f 2 = 2 • regularQuotient reduction ∧ f.f 4 = 4 • regularQuotient reduction := by
  dsimp only
  simp only [periodicQuotientMap_f, card_kernel]
  norm_num
  exact ⟨rfl, rfl⟩

/-- At degree two, the genuine map sends the generator basis element to twice its
actual image basis element. -/
example :
    ((periodicQuotientMap (R := ℤ) reduction reduction_surjective
      (Multiplicative.ofAdd (1 : ZMod 4)) generator).f 2).hom
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 4)) 1) =
      MonoidAlgebra.single (reduction (Multiplicative.ofAdd 1)) (2 : ℤ) := by
  rw [periodicQuotientMap_f, card_kernel]
  change (2 : ℕ) • (regularQuotient (R := ℤ) reduction).hom
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 4)) 1) = _
  rw [regularQuotient_single, two_nsmul, ← MonoidAlgebra.single_add]
  norm_num

open HigherToposTheory.BarCohomologyInflation HigherToposTheory.CyclicPeriodicBarHomotopy

/-- The genuine integral degree-five inflation from C₂ to C₄, expressed through
the actual homology of their periodic resolutions. -/
example :
    let g := Multiplicative.ofAdd (1 : ZMod 4)
    let A := Rep.trivial ℤ H ℤ
    let B := Rep.trivial ℤ G ℤ
    groupCohomology.map reduction (𝟙 B : Rep.res reduction A ⟶ B) 5 ≫
      (periodicHomologyIso g generator B 5).hom =
    (periodicHomologyIso (reduction g)
      (generator_image_of_surjective reduction reduction_surjective g generator) A 5).hom ≫
      HomologicalComplex.homologyMap (pullbackHomCochains reduction
        (periodicQuotientMap reduction reduction_surjective g generator)
        (𝟙 B : Rep.res reduction A ⟶ B)) 5 := by
  dsimp only
  exact periodicHomologyIso_natural reduction reduction_surjective _ generator _ 5

open HigherToposTheory.CyclicPeriodicInflation

set_option backward.isDefEq.respectTransparency false in
/-- The genuine degree-six periodic inflation for C₂→C₄ on integral cochains
takes the element 1 to 8. -/
example :
    let A := Rep.trivial ℤ H ℤ
    let B := Rep.trivial ℤ G ℤ
    (periodicModuleMap reduction reduction_surjective
      (Multiplicative.ofAdd (1 : ZMod 4)) generator (A := A) (B := B) (𝟙 B : Rep.res reduction A ⟶ B)).f 6 (1 : ℤ) = (8 : ℤ) := by
  dsimp only
  rw [periodicModuleMap_f_apply reduction reduction_surjective _ generator, card_kernel]
  rfl

/-- On the actual ordinary integral group cohomology the refinement from
C₂ to C₄ kills all classes in degree three and degree four. -/
example :
    let A := Rep.trivial ℤ H ℤ
    let B := Rep.trivial ℤ G ℤ
    groupCohomology.map reduction (A := A) (B := B) (𝟙 B : Rep.res reduction A ⟶ B) 3 = 0 ∧
      groupCohomology.map reduction (A := A) (B := B) (𝟙 B : Rep.res reduction A ⟶ B) 4 = 0 := by
  dsimp only
  constructor
  · apply groupCohomology_map_odd_eq_zero reduction reduction_surjective
      (Multiplicative.ofAdd (1 : ZMod 4)) generator _ 3 (by decide)
    rw [card_kernel]
    change Nat.card (ZMod 2) ∣ _
    simp [Nat.card_eq_fintype_card]
  · apply groupCohomology_map_even_eq_zero reduction reduction_surjective
      (Multiplicative.ofAdd (1 : ZMod 4)) generator _ 4 (by decide) (by decide)
    rw [card_kernel]
    change Nat.card (ZMod 4) ∣ _
    simp [Nat.card_eq_fintype_card]

end HigherToposTheory.Examples.CyclicPeriodicRefinement
