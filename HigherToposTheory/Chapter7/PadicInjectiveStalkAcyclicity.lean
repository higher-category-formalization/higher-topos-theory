module

public import HigherToposTheory.Chapter7.PadicFiniteFixedInjective

/-!
# Continuous acyclicity of injective abelian sheaf stalks

The native bar resolution computes ordinary group cohomology, and
injectivity of the coefficient representation makes every positive-degree
cycle a boundary. Applying this to the finite kernel-fixed coefficients
of an actual injective abelian sheaf's stalk, the ordinary finite-stage
comparison gives vanishing of its continuous cohomology in every positive
degree. This is the acyclicity prerequisite for the sheaf comparison in
HTT Warning 7.2.2.31 (April 2017, printed p.736 / PDF p.754).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Rep TopRep

universe u

namespace HigherToposTheory.WielandProfiniteSite

set_option backward.isDefEq.respectTransparency false in
/-- An injective ordinary representation has vanishing native group cohomology
in all positive degrees, by exactness of the actual bar resolution and
injectivity of the coefficient. -/
theorem groupCohomology_succ_subsingleton_injective (R G : Type u)
    [CommRing R] [Group G] (A : Rep R G) [Injective A] (n : ℕ) :
    Subsingleton (groupCohomology A (n + 1)) := by
  let P := Rep.barResolution R G
  let K := P.complex.linearYonedaObj R A
  have hExact : K.ExactAt (n + 1) := by
    apply (HomologicalComplex.exactAt_iff' K n (n + 1) (n + 2) (by simp) (by simp)).2
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    change P.complex.X (n + 1) ⟶ A at x
    change P.complex.d (n + 2) (n + 1) ≫ x = 0 at hx
    let t := (P.exact_succ n).descToInjective x hx
    refine ⟨t, ?_⟩
    change P.complex.d (n + 1) n ≫ t = x
    exact (P.exact_succ n).comp_descToInjective x hx
  change (P.complex.linearYonedaObj R A).ExactAt (n + 1) at hExact
  exact ModuleCat.subsingleton_of_isZero
    (hExact.isZero_homology.of_iso (groupCohomologyIso A (n + 1) P))

/-- Every actual injective abelian sheaf on the ordinary Wieland site has a
stalk coefficient whose continuous integral cohomology vanishes in every
positive degree. -/
theorem stalk_continuousCohomology_succ_subsingleton {p : ℕ} [Fact p.Prime]
    (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) [Injective F] (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) (abelianStalkTopRep F)) := by
  let A := abelianStalkDiscreteIntegralRep F
  let : DiscreteTopology (abelianStalkTopRep F) := A.property.1
  apply (continuousCohomology_subsingleton_iff_eventualOrdinary (abelianStalkTopRep F)
    A.property.2 (n + 1)).2
  intro k z
  let := injective_ordinaryFiniteRep_abelianStalk F k
  let := groupCohomology_succ_subsingleton_injective ℤ _
    (ordinaryFiniteRep (abelianStalkTopRep F) k) n
  exact ⟨k, le_rfl, Subsingleton.elim _ _⟩

end HigherToposTheory.WielandProfiniteSite
