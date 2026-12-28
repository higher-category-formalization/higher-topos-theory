module

public import HigherToposTheory.Chapter7.DisjointGeometricEtaleHypercoverCharts
public import HigherToposTheory.Chapter6.FinalInfinityTopos
public import HigherToposTheory.Chapter7.ToposShape.ShapeEquivalence

/-! The literal space-valued restriction on the hypercomplete affine étale model. -/

@[expose] public noncomputable section

open CategoryTheory SSet AlgebraicGeometry
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)]

def smallAffineBasis : Discrete I ⥤ SmallAffineEtale K :=
  affineInclusion K ⋙ (smallAffineEquiv K).inverse

/-- Restrict a hypersheaf on the actual small affine site to its geometric summands. -/
def hypersheafRestriction :
    (hypercompletion (EtaleSheaves K)).toSSet ⟶ presheaves (nerve (Discrete I)) :=
  (hypercompletion (EtaleSheaves K)).ι ≫
    (SiteSheaves.sheavesOnSite (nerveTopology (smallAffineTopology K))).ι ≫
    presheaves.restrict (nerveMap (smallAffineBasis K))

/-- A categorical-equivalence proof for the literal restriction suffices for coherent
transport of the named global-sections and constant-space functors. -/
theorem exists_chartSectionsTransport
    (h : categoricalEquivalences (hypersheafRestriction K))
    (q : GeometricMorphism.{u, u + 1} (presheaves (nerve (Discrete I))) spaces.{u}) :
    ∃ p : GeometricMorphism.{u, u + 1} (hypercompletion (EtaleSheaves K)).toSSet
        (presheaves (nerve (Discrete I))),
      p.pushforward = hypersheafRestriction K ∧
      AreHomotopic (p.pushforward ≫ q.pushforward) (namedEtaleSections K).pushforward ∧
      AreHomotopic (q.inverseImage ≫ p.inverseImage) (namedEtaleSections K).inverseImage := by
  obtain ⟨p, hp, _, _⟩ :=
    exists_geometricMorphism_of_equivalence (namedEtaleSections K).sourceTopos q.sourceTopos h
  let := (namedEtaleSections K).sourceTopos.quasicategory
  let := q.sourceTopos.quasicategory
  exact ⟨p, hp, areHomotopic_pushforward_to_spaces (p.comp q) (namedEtaleSections K),
    areHomotopic_inverseImage_to_spaces (p.comp q) (namedEtaleSections K)⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
