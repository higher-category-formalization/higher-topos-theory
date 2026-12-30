module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Reduced closed complement of an open immersion

The vanishing ideal sheaf of the closed complement of the range of an
open immersion gives its reduced induced closed subscheme. This identifies
the original immersion's range complement and supplies its scheme structure
for the geometric Nisnevich distinguished-square comparison.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

universe u

namespace HigherToposTheory.NisnevichGeometricCover

noncomputable section

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- The vanishing ideal sheaf of the complement of the range of the open immersion. -/
abbrev closedComplementIdeal : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨(Set.range j)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩

/-- The closed subscheme defined by the vanishing ideal of the complement. -/
abbrev closedComplement : Scheme.{u} := (closedComplementIdeal j).subscheme

/-- The inclusion into the original base scheme. -/
abbrev closedComplementι : closedComplement j ⟶ X := (closedComplementIdeal j).subschemeι

instance closedComplementι_isClosedImmersion : IsClosedImmersion (closedComplementι j) := by
  exact inferInstanceAs (IsClosedImmersion (closedComplementIdeal j).subschemeι)

/-- The inclusion has the actual complement of the range of the open immersion as its range. -/
theorem range_closedComplementι :
    Set.range (closedComplementι j) = (Set.range j)ᶜ := by
  exact (closedComplementIdeal j).range_subschemeι

/-- The closed complement is reduced: the affine cover consists of spectra
of quotients by radical vanishing ideals. -/
instance closedComplement_isReduced : IsReduced (closedComplement j) := by
  let I := closedComplementIdeal j
  change IsReduced I.subscheme
  let : ∀ i, IsReduced (I.subschemeCover.openCover.X i) := fun i ↦ by
    change X.affineOpens at i
    change IsReduced (Spec (.of (Γ(X, i) ⧸ I.ideal i)))
    let : _root_.IsReduced (Γ(X, i) ⧸ I.ideal i) := by
      apply (Ideal.isRadical_iff_quotient_reduced _).1
      change ((Scheme.IdealSheafData.vanishingIdeal _).ideal i).IsRadical
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
      exact PrimeSpectrum.isRadical_vanishingIdeal _
    infer_instance
  exact IsReduced.of_openCover I.subscheme I.subschemeCover.openCover

end

end HigherToposTheory.NisnevichGeometricCover
