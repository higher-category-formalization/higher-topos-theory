module

public import HigherToposTheory.Chapter7.DisjointGeometricEtaleSections
public import HigherToposTheory.Chapter7.BoundedHypercoverShapeEquivalence
public import HigherToposTheory.Chapter7.ToposShape.ShapeMorphism
import all HigherToposTheory.Chapter7.BoundedHypercoverProSpace
import all HigherToposTheory.Chapter7.BoundedHypercoverShapeComparison
import HigherToposTheory.Chapter7.HypercoverSplitGlobalSectionsRecognition
public import Mathlib.CategoryTheory.EssentiallySmall

/-!
# The canonical bounded hypercover comparison for a finite union of geometric points
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite SSet AlgebraicGeometry
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.HypercoverIndex HigherToposTheory.HoyoisTestSpaceNaturality
  HigherToposTheory.ToposShape HigherToposTheory.LocalModelStructure
open HigherToposTheory.HoyoisFullDHI HigherToposTheory.StrictHypercoverMapping

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)]

instance baseIsAffine : IsAffine (base K) :=
  inferInstanceAs (IsAffine (∐ summands K))

/-- The terminal affine chart is the whole disjoint scheme, represented by its global ring. -/
def affineTerminalChart : (base K).AffineEtale :=
  Scheme.AffineEtale.mk (base K).isoSpec.inv

set_option backward.isDefEq.respectTransparency false in
def affineTerminalChartIsTerminal : IsTerminal (affineTerminalChart K) := by
  let F := Scheme.AffineEtale.Spec (base K)
  let e : F.obj (affineTerminalChart K) ≅ terminalChart K :=
    MorphismProperty.Over.isoMk (base K).isoSpec.symm (Category.comp_id _)
  exact IsTerminal.ofUniqueHom
    (fun T ↦ F.preimage ((terminalChartIsTerminal K).from (F.obj T) ≫ e.inv))
    (fun T f ↦ by
      apply F.map_injective
      rw [Functor.map_preimage]
      apply (cancel_mono e.hom).mp
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (terminalChartIsTerminal K).hom_ext _ _)

abbrev SmallAffineEtale := SmallModel (base K).AffineEtale

def smallAffineEquiv : SmallAffineEtale K ≌ (base K).AffineEtale :=
  (equivSmallModel _).symm

abbrev smallAffineTerminal := (smallAffineEquiv K).inverse.obj (affineTerminalChart K)

def smallAffineTerminalIsTerminal : IsTerminal (smallAffineTerminal K) :=
  IsTerminal.isTerminalObj (smallAffineEquiv K).inverse _ (affineTerminalChartIsTerminal K)

def smallAffineTopology : GrothendieckTopology (SmallAffineEtale K) :=
  (smallAffineEquiv K).functor.inducedTopology (Scheme.AffineEtale.topology (base K))

/-- The chosen small site compares with the ordinary étale topos of the actual scheme. -/
def smallAffineEtaleSheafEquiv :
    Sheaf (smallAffineTopology K) (Type u) ≌ Sheaf (etaleTopology K) (Type u) :=
  ((smallAffineEquiv K).functor.sheafInducedTopologyEquivOfIsCoverDense
    (Scheme.AffineEtale.topology (base K)) (Type u)).trans
      (Scheme.AffineEtale.sheafEquiv (S := base K) (Type u))

abbrev EtaleSheaves : SSet.{u + 1} :=
  (SiteSheaves.sheavesOnSite (nerveTopology (smallAffineTopology K))).toSSet

/-- The named global-sections geometric morphism of the hypercomplete affine étale model. -/
def namedEtaleSections :
    GeometricMorphism.{u, u + 1} (hypercompletion (EtaleSheaves K)).toSSet spaces.{u} :=
  let A := fixedGlobalSectionsSiteData (smallAffineTopology K)
  namedGlobalSections (smallAffineTopology K) (smallAffineTerminalIsTerminal K)
    A.a A.L A.ha A.hL A.haLex A.hLLex

/-- The canonical directed comparison on the actual finite disjoint scheme's affine étale site. -/
def etaleShapeComparison :
    Edge (toposShape (namedEtaleSections K))
      (boundedProVertex (smallAffineTopology K) (smallAffineTerminal K)) :=
  let A := fixedGlobalSectionsSiteData (smallAffineTopology K)
  boundedActualProComparison (smallAffineTopology K) (smallAffineTerminalIsTerminal K)
    A.a A.L A.ha A.hL A.haLex A.hLLex

theorem etaleShapeComparison_isIso : IsIso (homMk (etaleShapeComparison K)) :=
  boundedActualProComparison_isIso_of_site (smallAffineTopology K) (smallAffineTerminalIsTerminal K)

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
