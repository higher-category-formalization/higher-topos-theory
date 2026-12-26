module

public import HigherToposTheory.Chapter5.CompactSpacesRelativeIntegralHomology
public import HigherToposTheory.Chapter5.SimplicialCoverShortExact
public import HigherToposTheory.Chapter5.WallRelativeConeTransport

import HigherToposTheory.Chapter5.RealizedMappingCylinder
import HigherToposTheory.Chapter5.WallCoverHomotopyEquivalence
import all HigherToposTheory.Chapter5.WallNormalizedChainDomination

/-!
# Normalized covering chains of the mapping-cylinder pair

For a simplicial map into a Kan complex with a fixed cover classifier, the
actual mapping-cylinder pair has the same relative homology over the group
ring as the cone of the original normalized covering-chain map.
-/

public section

open CategoryTheory Limits HomologicalComplex
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

variable {G : Type u} [Group G] {K X : SSet.{u}}

private theorem coverNormalizedChainComplexMap_congr {f g : K ⟶ X}
    (h : f = g) (α : X ⟶ BG G) :
    coverNormalizedChainComplexMap f α =
      eqToHom (congrArg (fun k : K ⟶ X ↦ coverNormalizedChainComplex (k ≫ α)) h) ≫
        coverNormalizedChainComplexMap g α := by
  cases h
  simp

private noncomputable def mappingCylinderCoverSourceIso (f : K ⟶ X) (α : X ⟶ BG G) :
    coverNormalizedChainComplex ((mappingCylinderPair f).hom ≫ cylProj f ≫ α) ≅
      coverNormalizedChainComplex (f ≫ α) :=
  eqToIso (congrArg coverNormalizedChainComplex
    ((Category.assoc (cylLeft f) (cylProj f) α).symm.trans
      (congrArg (fun k ↦ k ≫ α) (cylLeft_comp_proj f))))

private theorem mappingCylinderCoverSquare (f : K ⟶ X) (α : X ⟶ BG G) :
    coverNormalizedChainComplexMap (mappingCylinderPair f).hom (cylProj f ≫ α) ≫
        coverNormalizedChainComplexMap (cylProj f) α =
      (mappingCylinderCoverSourceIso f α).hom ≫ coverNormalizedChainComplexMap f α := by
  change coverNormalizedChainComplexMap (cylLeft f) (cylProj f ≫ α) ≫ _ = _
  rw [← normalizedCoverMap_comp]
  refine (coverNormalizedChainComplexMap_congr (cylLeft_comp_proj f) α).trans ?_
  rfl

/-- The cone map of the strict cylinder projection square on normalized covering chains.
On the source it uses the equality of the two pulled-back classifiers. -/
noncomputable def mappingCylinderCoverConeMap (f : K ⟶ X) (α : X ⟶ BG G) :
    homotopyCofiber
        (coverNormalizedChainComplexMap (mappingCylinderPair f).hom (cylProj f ≫ α)) ⟶
      homotopyCofiber (coverNormalizedChainComplexMap f α) :=
  wallRelativeConeMapOfHomotopy (Homotopy.ofEq (mappingCylinderCoverSquare f α))

/-- The cylinder projection induces a quasi-isomorphism on the relative normalized
covering-chain cones over the fixed group ring. -/
theorem quasiIso_mappingCylinderCoverConeMap [X.KanComplex] (f : K ⟶ X) (α : X ⟶ BG G) :
    QuasiIso (mappingCylinderCoverConeMap f α) := by
  have hp : simplicialGeometricWeakEquivalences (cylProj f) :=
    RealizedMappingCylinder.projection_isWeakHomotopyEquivalence f
  let : QuasiIso (coverNormalizedChainComplexMap (cylProj f) α) :=
    quasiIso_coverNormalizedChainComplexMap_of_geometric hp α
  let : QuasiIso (mappingCylinderCoverSourceIso f α).hom :=
    quasiIso_of_isIso _
  exact quasiIso_wallRelativeConeMapOfHomotopy
    (a := (mappingCylinderCoverSourceIso f α).hom)
    (b := coverNormalizedChainComplexMap (cylProj f) α)
    (Homotopy.ofEq (mappingCylinderCoverSquare f α))

/-- In each degree, the normalized covering-chain cokernel of the actual mapping-cylinder
pair has the homology of the cone of the original covering-chain map over `ℤ[G]`. -/
noncomputable def mappingCylinderCoverCokernelHomologyIso [X.KanComplex] (f : K ⟶ X)
    (α : X ⟶ BG G) (n : ℕ) :
    (cokernel (coverNormalizedChainComplexMap (mappingCylinderPair f).hom
      (cylProj f ≫ α))).homology n ≅
      (homotopyCofiber (coverNormalizedChainComplexMap f α)).homology n := by
  let S := ShortComplex.cokernelSequence
    (coverNormalizedChainComplexMap (mappingCylinderPair f).hom (cylProj f ≫ α))
  let comparison := wallRelativeConeToCokernel S
  let : QuasiIso comparison :=
    quasiIso_wallRelativeConeToCokernel S
      (coverNormalizedChainComplex_shortExact (mappingCylinderPair f).hom (cylProj f ≫ α))
  let : QuasiIso (mappingCylinderCoverConeMap f α) := quasiIso_mappingCylinderCoverConeMap f α
  exact (isoOfQuasiIsoAt comparison n).symm ≪≫ isoOfQuasiIsoAt (mappingCylinderCoverConeMap f α) n

end HigherToposTheory
