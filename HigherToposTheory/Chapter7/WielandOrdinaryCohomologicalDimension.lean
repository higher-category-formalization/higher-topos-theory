module

public import HigherToposTheory.Chapter7.PadicSheafContinuousCohomology
public import HigherToposTheory.Chapter7.PadicContinuousDimension

/-!
# Ordinary abelian sheaf cohomological dimension of the Wieland site

For every prime, the actual ordinary Wieland site has cohomological
dimension two for small-universe abelian sheaves: every degree above
two vanishes and some actual sheaf has nonzero degree-two cohomology.
This is the ordinary sheaf-cohomological part of the calculation cited
in HTT Warning 7.2.2.31 (April 2017, printed p.736 / PDF p.754).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime]

/-- All actual ordinary small abelian sheaf cohomology groups on the original
Wieland site in degrees above two vanish. -/
theorem wielandSheafH_subsingleton_of_three_le
    (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) (d : ℕ) (hd : 3 ≤ d) :
    Subsingleton (Sheaf.H F d) := by
  let A := abelianStalkDiscreteIntegralRep F
  let : DiscreteTopology (abelianStalkTopRep F) := A.property.1
  have h := continuousCohomology_subsingleton_of_three_le (abelianStalkTopRep F) A.property.2 d hd
  exact ⟨fun x y => (wielandSheafContinuousCohomologyEquiv F d).injective (h.elim _ _)⟩

set_option backward.isDefEq.respectTransparency false in
/-- For every prime the actual abelian sheaf of trivial integral coefficients
has nontrivial ordinary H², via the native continuous carry class. -/
theorem wielandSheaf_nontrivial_H2 (p : ℕ) [Fact p.Prime] :
    ∃ F : Sheaf (wielandTopology p) AddCommGrpCat.{0}, Nontrivial (Sheaf.H F 2) := by
  let A : DiscreteIntegralRep p :=
    ⟨integralTrivialRep p, inferInstance, fun a => by
      change Continuous (fun _ : ℤ_[p] => a)
      exact continuous_const⟩
  let F := (discreteIntegralToAbelianSheaf p).obj A
  let e := discreteIntegralSheafContinuousCohomologyEquiv A 2
  let c : continuousCohomology 2 A.obj := carryClass p
  refine ⟨F, ⟨⟨e.symm c, 0, ?_⟩⟩⟩
  intro h
  have he := congrArg e h
  change e (e.symm c) = e 0 at he
  rw [AddEquiv.apply_symm_apply, map_zero] at he
  exact carryClass_ne_zero p he

/-- The sharp cohomological dimension of the original ordinary Wieland site
for small abelian sheaves: every degree above two vanishes, and degree two
does not vanish for every sheaf. -/
theorem wielandOrdinarySheafCohomologicalDimensionTwo (p : ℕ) [Fact p.Prime] :
    (∀ (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) (d : ℕ), 3 ≤ d →
      Subsingleton (Sheaf.H F d)) ∧
    (∃ F : Sheaf (wielandTopology p) AddCommGrpCat.{0}, Nontrivial (Sheaf.H F 2)) :=
  ⟨wielandSheafH_subsingleton_of_three_le, wielandSheaf_nontrivial_H2 p⟩

end HigherToposTheory.WielandProfiniteSite
