module

public import HigherToposTheory.Chapter7.WielandSpecializeData
import HigherToposTheory.Chapter7.WielandLiftExtension

/-!
# Extending shuffle prescriptions to natural four-output operations

Equivariance determines the value on every permutation translate from
the prescription at the identity, in particular for every starting vertex
of an alternating shuffle.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Exchange

/-- A compatible prescription extends equivariantly to all permutation chains.
The natural operation complex supplies both the vertex and positive-degree fillings. -/
theorem extension (P : Prescription) :
    ∃ F : C ⟶ complex, (∀ g, N (L g) ≫ F = F ≫ rho g) ∧
      ∀ n p, image n p ≫ F.f n = P.D n p :=
  ShuffleLift.extension P.data

variable (P : Prescription) {F : C ⟶ complex}
  (he : ∀ g, N (L g) ≫ F = F ≫ rho g)
  (hv : ∀ n p, image n p ≫ F.f n = P.D n p)

include he hv

/-- Translating a prescribed shuffle permutes the four outputs. -/
theorem translated (n p : ℕ) (g : Exchange.S) :
    (image n p ≫ (N (L g)).f n) ≫ F.f n = P.D n p ≫ (rho g).f n := by
  have h := HomologicalComplex.congr_hom (he g) n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
  rw [Category.assoc, h, ← Category.assoc, hv]

/-- Evaluate a shuffle starting at any vertex after its inclusion in permutation chains. -/
theorem shuffle_translate (n p : ℕ) (v : Walk.V) :
    (Walk.shuffle n p v ≫ (normalizedChainComplexMap inclusion R).f n) ≫ F.f n =
      P.D n p ≫ (rho (embed v)).f n := by
  rw [image_translate, translated P he hv]

end HigherToposTheory.WielandTower.FourOp.Specialize
