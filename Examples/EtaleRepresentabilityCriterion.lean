module

import HigherToposTheory.Chapter6.EtaleRepresentability.Representability
import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Converse

/-! Combining HTT 6.3.5.25 and 6.3.5.26 gives a universality test
when the target is representable and the pointwise fiber bound is known. -/

open CategoryTheory Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentableUniversal
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms

universe u

namespace HigherToposTheory

example (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (target : IsRepresentableLTopSheaf ((functionSpaceVertexEquiv _ _).symm
      (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).val))
    (bound : ∀ Z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
      HasEssentiallyCardinalSmallFibers Cardinal.univ.{u, u + 1} (lTopEdgeAt.{u} α Z)) :
    IsRepresentableByEtaleMorphism α ↔ IsUniversalLTopSheafMorphism α := by
  refine ⟨fun h ↦ (universal_and_smallFibers_of_representableByEtaleMorphism h).1, fun hu ↦ ?_⟩
  exact isRepresentableByEtaleMorphism_of_universal_smallFibers hu
    ((hasEssentiallySmallFibersOnLTop_iff_cardinalSmall α).2 bound) target

end HigherToposTheory
