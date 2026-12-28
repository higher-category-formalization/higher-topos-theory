module

public import HigherToposTheory.Chapter7.WielandCyclicClasses
public import HigherToposTheory.Chapter7.WielandResolutionTuple
public import HigherToposTheory.Chapter7.WielandResolutionCriterion

/-!
# Detecting cyclic nerve classes in the free resolution

The pointed class is read on the alternating simplices of the cyclic nerve.
In positive degrees these coefficients give the values of the unstable map
on free generators. At or below the shift, pointedness and positivity both
force the coefficient to vanish.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

variable (M : UnstableModule) (s t : ℕ)

/-- Classes into the shifted product correspond to actual resolution cochains. -/
noncomputable def cyclicDetection :
    PClass b2 (gemPoint (generatorDegree M s t)) ≃
      ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single t)) :=
  (cyclicClassEquiv _).trans (resolutionTupleEquiv M s t)

/-- A positive generator records evaluation on the corresponding alternating simplex. -/
theorem cyclicDetection_gen (f : PMap b2 (gemPoint (generatorDegree M s t)))
    (i : Σ k, (syzygy M s).grade k) (hi : t < i.1) :
    shiftedPolynomialEquiv t i.1 hi ((cyclicDetection M s t f.homotopyClass).map i.1
      (freeGen (fun p : Σ k, (syzygy M s).grade k => p.1) i)) =
        evalAlt (f.map ≫ gemProjection (generatorDegree M s t) i) :=
  (resolutionTupleEquiv_gen M s t _ i hi).trans (cyclicClassEquiv_mk _ f i)

/-- The class of the constant map has zero obstruction in every source degree. -/
theorem cyclicDetection_const (k : ℕ) (v : ((projectiveResolution M).P s).grade k) :
    (cyclicDetection M s t RelativeMorphism.const.homotopyClass).map k v = 0 := by
  change (resolutionTupleEquiv M s t (cyclicClassEquiv _ _)).map k v = 0
  rw [cyclicClassEquiv_const]
  exact resolutionTupleEquiv_zero M s t k v

/-- A zero cochain detects the constant class, including for a shifted product. -/
theorem cyclicDetection_eq_const (a : PClass b2 (gemPoint (generatorDegree M s t)))
    (ha : ∀ k v, (cyclicDetection M s t a).map k v = 0) :
    a = RelativeMorphism.const.homotopyClass := by
  apply (cyclicDetection M s t).injective
  have h : (cyclicDetection M s t a).map =
      (cyclicDetection M s t RelativeMorphism.const.homotopyClass).map := by
    funext k
    apply LinearMap.ext
    intro v
    exact (ha k v).trans (cyclicDetection_const M s t k v).symm
  have inj {A B : SquareAction} : Function.Injective (@SquareAction.Hom.map A B) := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ hfg
    change f = g at hfg
    subst g
    rfl
  exact inj h

end HigherToposTheory.WielandTower
