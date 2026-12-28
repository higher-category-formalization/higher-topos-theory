module

public import HigherToposTheory.Chapter7.SmallEtaleAffineDerivedEquivalence
public import HigherToposTheory.Chapter7.SmallEtaleAffineSheafRestriction
public import HigherToposTheory.Chapter7.HypercoverShapeCoefficients

/-! The derived equivalence on the actual affine and hull hypercompletions. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.StrictHypercoverMapping
open HigherToposTheory.FilteredDiagonalBaseChange
open scoped Simplicial
attribute [local instance] diagramSimplicialEnrichment HigherToposTheory.kanQuillenModelCategory

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

variable (X : Scheme.{u})

abbrev hullHypersheaves : SSet.{u + 1} := Hypersheaves (topology X)

theorem exists_derivedAffineHypersheafRestriction :
    ∃ r : hullHypersheaves X ⟶ affineHypersheaves X,
      categoricalEquivalences r ∧ AreHomotopic
        ((affineRanLocalNerve X ≫ (hullModels X).F) ≫ r) (affineModels X).F := by
  let E := affineRanLocalNerve X ≫ (hullModels X).F
  have hE : categoricalEquivalences E :=
    categoricalEquivalences.comp_mem _ _ (affineRanLocalNerve_categoricalEquivalence X)
      (hullModels X).heF
  let : (bifibrantNerve (affineModels X).M).Quasicategory :=
    bifibrantNerve_localModel_quasicategory _ _ (affineModels X).hMcof (affineModels X).hMw
  let : (Sheaves (topology X)).Quasicategory := fullSubcategory_quasicategory _
  let : (hullHypersheaves X).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨g, hg, hg'⟩ := (categoricalEquivalences_iff_exists_inverse E).1 hE
  have hgCE : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨E, hg', hg⟩
  refine ⟨g ≫ (affineModels X).F, categoricalEquivalences.comp_mem _ _ hgCE (affineModels X).heF,
    ?_⟩
  have he : AreHomotopic (E ≫ g) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg
  simpa only [Category.assoc, Category.id_comp, E] using he.comp_right (affineModels X).F

/-- The chosen global sections on the finite-limit small étale site. -/
def hullHypersheafSections : GeometricMorphism.{u, u + 1} (hullHypersheaves X) spaces.{u} :=
  let A := hullModels X
  namedGlobalSections (topology X) (terminalIsTerminal (C := Site X))
    A.a A.L A.ha A.hL A.haLex A.hLLex

/-- The named affine global sections, with inverse image the literal constant family
followed by the two chosen reflectors. -/
def affineHypersheafSections : GeometricMorphism.{u, u + 1} (affineHypersheaves X) spaces.{u} :=
  let C := AffineSite X
  let J := smallAffineTopology X
  let D := (SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op
  let A := affineModels X
  let : FunctorToTypes.Small.{u} D :=
    fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} _))
  let : D.Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  let e := limitGeometricMorphism isInfinityTopos_spaces D
  let s : GeometricMorphism.{u, u + 1} (Sheaves J) (presheaves (nerve C)) :=
    ⟨isInfinityTopos_sheavesOnSite (nerveTopology J), e.sourceTopos,
      (SiteSheaves.sheavesOnSite (nerveTopology J)).ι, A.a, A.ha, A.haLex⟩
  let h : GeometricMorphism.{u, u + 1} (Hypersheaves J) (Sheaves J) :=
    ⟨isInfinityTopos_hypercompletion_sheavesOnSite C J, s.sourceTopos,
      (hypercompletion (Sheaves J)).ι, A.L, A.hL, A.hLLex⟩
  (h.comp s).comp e

/-- On a test space, the affine constant-space functor uses the original affine reflectors. -/
theorem affineHypersheafSections_inverseImage (K : KanCat.{u}) :
    (affineHypersheafSections X).inverseImage.app (op ⦋0⦌) (spaces.ofKan K) =
      ((affineModels X).a ≫ (affineModels X).L).app (op ⦋0⦌)
        (presheaves.const (nerve (AffineSite X)) K) := by
  have h : (diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (AffineSite X)).op)
      spaces.{u}).app (op ⦋0⦌) (spaces.ofKan K) = presheaves.const (nerve (AffineSite X)) K := by
    apply (presheaves.vertexEquiv (nerve (AffineSite X))).injective
    rw [presheaves.vertexEquiv_const]
    exact diagonalFunctor_vertex _ _ _
  exact congrArg (((affineModels X).a ≫ (affineModels X).L).app (op ⦋0⦌)) h

/-- The derived restriction intertwines the named constant-space and global-sections functors. -/
theorem exists_derivedAffineSectionsTransport :
    ∃ p : GeometricMorphism.{u, u + 1} (hullHypersheaves X) (affineHypersheaves X),
      AreHomotopic ((affineRanLocalNerve X ≫ (hullModels X).F) ≫ p.pushforward)
        (affineModels X).F ∧
      AreHomotopic (p.pushforward ≫ (affineHypersheafSections X).pushforward)
        (hullHypersheafSections X).pushforward ∧
      AreHomotopic ((affineHypersheafSections X).inverseImage ≫ p.inverseImage)
        (hullHypersheafSections X).inverseImage := by
  obtain ⟨r, hr, hR⟩ := exists_derivedAffineHypersheafRestriction X
  let q := affineHypersheafSections X
  let pH := hullHypersheafSections X
  obtain ⟨p, hp, _, _⟩ :=
    exists_geometricMorphism_of_equivalence pH.sourceTopos q.sourceTopos hr
  exact ⟨p, hp.symm ▸ hR, areHomotopic_pushforward_to_spaces (p.comp q) pH,
    areHomotopic_inverseImage_to_spaces (p.comp q) pH⟩

end HigherToposTheory.SmallEtaleLimitSite
