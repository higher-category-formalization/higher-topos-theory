module

import HigherToposTheory.Chapter7.WielandFiniteSiteSheaves

/-!
# Covers on the finite-action site

Unlike on single orbits, the empty sieve can cover, and a nonempty sieve
can fail to cover. The latter occurs on the square of the two-element orbit.
-/

open CategoryTheory Limits
open HigherToposTheory.WielandProfiniteSite

noncomputable section

namespace HigherToposTheoryExamples.WielandFiniteSite

variable (p : ℕ) [Fact p.Prime]

/-- The empty finite action in the small model. -/
def emptyAction : FiniteSite p := by
  letI : Fintype (trivialContinuousZpSet p Empty).carrier := inferInstanceAs (Fintype Empty)
  exact (finiteSiteEquiv p).inverse.obj (asFiniteAction p (trivialContinuousZpSet p Empty))

example : (⊥ : Sieve (emptyAction p)) ∈ finiteTopology p _ := by
  let _ : Fintype (trivialContinuousZpSet p Empty).carrier := inferInstanceAs (Fintype Empty)
  let X := asFiniteAction p (trivialContinuousZpSet p Empty)
  intro x
  exact Empty.elim ((finiteSiteEquiv p).counitIso.hom.app X |>.hom.hom x)

/-- The arrows to the product whose two projections agree. -/
def diagonalSieve (X : FiniteSite p) : Sieve (X ⨯ X) where
  arrows _ f := f ≫ prod.fst = f ≫ prod.snd
  downward_closed := by
    intro Y Z f hf g
    change f ≫ prod.fst = f ≫ prod.snd at hf
    simp only [Category.assoc, hf]

/-- If this sieve covers, every pair of endomorphisms agrees. -/
private theorem eq_of_diag_cover (X : FiniteSite p)
    (h : diagonalSieve p X ∈ finiteTopology p _) (a b : X ⟶ X) : a = b := by
  have he : (prod.fst : X ⨯ X ⟶ X) = prod.snd := by
    apply (finitePoints p).map_injective
    ext x
    obtain ⟨Y, f, hf, y, rfl⟩ := (mem_finiteTopology_iff p _).1 h x
    change f ≫ prod.fst = f ≫ prod.snd at hf
    simpa using ConcreteCategory.congr_hom (congrArg (finitePoints p).map hf) y
  simpa using congrArg (prod.lift a b ≫ ·) he

/-- The translation interchanges the two points of the level-one orbit at 2. -/
example :
    let X := (orbitInclusion 2).obj ⟨1⟩
    diagonalSieve 2 X (prod.lift (𝟙 X) (𝟙 X)) ∧ diagonalSieve 2 X ∉ finiteTopology 2 _ := by
  let A : WielandObj 2 := ⟨1⟩
  let X := (orbitInclusion 2).obj A
  refine ⟨by change prod.lift (𝟙 X) (𝟙 X) ≫ prod.fst = prod.lift (𝟙 X) (𝟙 X) ≫ prod.snd
             simp, ?_⟩
  intro h
  have he : (𝟙 A) = translate (p := 2) 1 1 :=
    (orbitInclusion 2).map_injective (eq_of_diag_cover 2 X h _ _)
  have h₀ := congrArg (fun f : A ⟶ A ↦ f.toFun 0) he
  change (0 : ZMod (2 ^ 1)) = (translate (p := 2) 1 1).toFun 0 at h₀
  rw [translate_zero_apply] at h₀
  exact (by decide : (0 : ZMod (2 ^ 1)) ≠ 1) h₀

/-- A representable at any level, extended to the finite site and regarded as
an internally zero-truncated space-valued sheaf, recovers the original action. -/
example (n : ℕ) :
    let F := (wielandTopology p).yoneda.obj (⟨n⟩ : WielandObj p)
    let T := (internalFiniteSheavesEquiv p).inverse.obj ((finiteSiteSheafEquiv p).inverse.obj F)
    ((internalOrbitSheavesEquivContinuousZpSet p).functor.obj
      ((internalFiniteSheavesEquivOrbit p).functor.obj T)) ≅ quotientContinuousZpSet p n := by
  intro F T
  let e := (internalFiniteSheavesEquivOrbitIso p).app T ≪≫
    (finiteSiteSheafEquiv p).functor.mapIso
      ((internalFiniteSheavesEquiv p).counitIso.app ((finiteSiteSheafEquiv p).inverse.obj F)) ≪≫
    (finiteSiteSheafEquiv p).counitIso.app F
  exact (sheafToContinuousZpSet p).mapIso e ≪≫ yonedaContinuousZpSetIso p n

end HigherToposTheoryExamples.WielandFiniteSite

end
