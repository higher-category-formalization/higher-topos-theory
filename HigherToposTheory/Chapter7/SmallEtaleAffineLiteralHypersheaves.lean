module

public import HigherToposTheory.Chapter7.SmallEtaleAffineCoherentCounit

/-! The literal affine hypersheaf equivalence and its named geometric functors. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.StrictHypercoverMapping
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite

universe u
variable (X : Scheme.{u})

/-- On the exact derived right Kan image, literal reindexing agrees with the original
affine comparison by the original counit. -/
theorem nativeAffineRanComparison : NativeAffineRanComparison X := by
  change AreHomotopic (affineRanLocalNerve X ≫ modelToPresheaves (topology X) ≫ restrictAffineSpaces X)
    (modelToPresheaves (smallAffineTopology X))
  rw [nativeAffineRan_reindex]
  simpa only [Category.id_comp] using (restrictRanLocalNerve_areHomotopic_id X).comp_right
    (modelToPresheaves (smallAffineTopology X))

/-- Literal precomposition along the actual small affine étale inclusion, corestricted to the
chosen hypersheaf categories. -/
def literalAffineHypersheafRestriction : hullHypersheaves X ⟶ affineHypersheaves X :=
  (exists_literalAffineHypersheafEquivalence X (nativeAffineRanComparison X)).choose

/-- The actual affine hypersheaf restriction is a categorical equivalence. -/
theorem literalAffineHypersheafRestriction_categoricalEquivalence :
    categoricalEquivalences (literalAffineHypersheafRestriction X) :=
  (exists_literalAffineHypersheafEquivalence X (nativeAffineRanComparison X)).choose_spec.1

/-- After the original fully faithful inclusions the equivalence is literal presheaf
restriction as a simplicial map. -/
theorem literalAffineHypersheafRestriction_toPresheaves :
    literalAffineHypersheafRestriction X ≫ hypersheavesToPresheaves (smallAffineTopology X) =
      hypersheavesToPresheaves (topology X) ≫ restrictAffineSpaces X :=
  (exists_literalAffineHypersheafEquivalence X (nativeAffineRanComparison X)).choose_spec.2.1

/-- Restricting the original derived right Kan extension recovers the chosen affine
hypersheaf comparison. -/
theorem literalAffineHypersheafRestriction_derived :
    AreHomotopic ((affineRanLocalNerve X ≫ (hullModels X).F) ≫ literalAffineHypersheafRestriction X)
      (affineModels X).F :=
  (exists_literalAffineHypersheafEquivalence X (nativeAffineRanComparison X)).choose_spec.2.2

/-- The presheaf vertex of a restricted hypersheaf is its literal restriction. -/
theorem literalAffineHypersheafRestriction_vertex (x : (hullHypersheaves X) _⦋0⦌) :
    (hypersheavesToPresheaves (smallAffineTopology X)).app (op ⦋0⦌)
      ((literalAffineHypersheafRestriction X).app (op ⦋0⦌) x) =
    (restrictAffineSpaces X).app (op ⦋0⦌) ((hypersheavesToPresheaves (topology X)).app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (congr_app (literalAffineHypersheafRestriction_toPresheaves X) _) x

/-- The same strict comparison holds on actual hypersheaf arrows. -/
theorem literalAffineHypersheafRestriction_arrow (e : (Δ[1] : SSet.{u + 1}) ⟶ hullHypersheaves X) :
    (e ≫ literalAffineHypersheafRestriction X) ≫ hypersheavesToPresheaves (smallAffineTopology X) =
      e ≫ hypersheavesToPresheaves (topology X) ≫ restrictAffineSpaces X := by
  rw [Category.assoc, literalAffineHypersheafRestriction_toPresheaves]

/-- The literal hypersheaf restriction is the pushforward of a geometric equivalence
intertwining the two named hypercomplete constants and global sections. -/
theorem exists_literalAffineSectionsTransport :
    ∃ p : GeometricMorphism.{u, u + 1} (hullHypersheaves X) (affineHypersheaves X),
      p.pushforward = literalAffineHypersheafRestriction X ∧
      AreHomotopic (p.pushforward ≫ (affineHypersheafSections X).pushforward)
        (hullHypersheafSections X).pushforward ∧
      AreHomotopic ((affineHypersheafSections X).inverseImage ≫ p.inverseImage)
        (hullHypersheafSections X).inverseImage ∧
      AreHomotopic ((hullHypersheafSections X).inverseImage ≫ p.pushforward)
        (affineHypersheafSections X).inverseImage := by
  let q := affineHypersheafSections X
  let h := hullHypersheafSections X
  obtain ⟨p, hp, _, hi⟩ := exists_geometricMorphism_of_equivalence h.sourceTopos q.sourceTopos
    (literalAffineHypersheafRestriction_categoricalEquivalence X)
  have hc := areHomotopic_inverseImage_to_spaces (p.comp q) h
  refine ⟨p, hp, areHomotopic_pushforward_to_spaces (p.comp q) h, hc, ?_⟩
  have hId : AreHomotopic (p.inverseImage ≫ p.pushforward) (𝟙 _) := hp.symm ▸ hi
  have h₁ := hc.symm.comp_right p.pushforward
  have h₂ := hId.comp_left q.inverseImage
  simpa only [GeometricMorphism.comp, Category.assoc, Category.comp_id] using h₁.trans
    (by simpa only [GeometricMorphism.comp, Category.assoc, Category.comp_id] using h₂)

end HigherToposTheory.SmallEtaleLimitSite
