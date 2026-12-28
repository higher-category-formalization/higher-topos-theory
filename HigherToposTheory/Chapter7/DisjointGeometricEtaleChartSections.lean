module

public import HigherToposTheory.Chapter7.DisjointGeometricEtaleHypersheafEquivalence
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
public import HigherToposTheory.Chapter7.BoundedHypercoverProSpace
import HigherToposTheory.Chapter7.InfinityToposPoints

/-! Global sections and constants through literal hypersheaf restriction. -/

@[expose] public noncomputable section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.FilteredDiagonalBaseChange HigherToposTheory.ToposShape

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

/-- Diagram shape of the literal space-valued presheaves on the geometric summands. -/
abbrev chartIndex (I : Type u) : SSet.{u + 1} :=
  (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Discrete I)).op

/-- The constant-diagram and product adjunction on the geometric summands. -/
def chartSections (I : Type u) :
    GeometricMorphism.{u, u + 1} (presheaves (nerve (Discrete I))) spaces.{u} :=
  let : FunctorToTypes.Small.{u} (chartIndex I) :=
    fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} _))
  let : (chartIndex I).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  limitGeometricMorphism isInfinityTopos_spaces (chartIndex I)

theorem chartSections_inverseImage (I : Type u) :
    (chartSections I).inverseImage = diagonalFunctor (chartIndex I) spaces.{u} :=
  rfl

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

/-- Restricting to the actual affine charts carries named hypercomplete global sections and
constant spaces to the product and diagonal. Its induced shape map with the named sections
is an isomorphism. -/
theorem exists_chartShapeTransport :
    ∃ p : GeometricMorphism.{u, u + 1} (hypercompletion (EtaleSheaves K)).toSSet
        (presheaves (nerve (Discrete I))),
      p.pushforward = hypersheafRestriction K ∧
      AreHomotopic (p.pushforward ≫ (chartSections I).pushforward) (namedEtaleSections K).pushforward ∧
      AreHomotopic ((chartSections I).inverseImage ≫ p.inverseImage) (namedEtaleSections K).inverseImage ∧
      IsIso (shapeMap p (chartSections I) (namedEtaleSections K)) := by
  let q := chartSections I
  let r := namedEtaleSections K
  let := q.sourceTopos.quasicategory
  let := r.sourceTopos.quasicategory
  obtain ⟨p, hp, h₁, h₂⟩ :=
    exists_geometricMorphism_of_equivalence r.sourceTopos q.sourceTopos
      (hypersheafRestriction_categoricalEquivalence K)
  have hinv : categoricalEquivalences p.inverseImage :=
    (categoricalEquivalences_iff_exists_inverse _).2
      ⟨p.pushforward, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hp ▸ h₂),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hp ▸ h₁)⟩
  exact ⟨p, hp, areHomotopic_pushforward_to_spaces (p.comp q) r,
    areHomotopic_inverseImage_to_spaces (p.comp q) r,
    (isShapeEquivalence_iff p q q r).1 (isShapeEquivalence_of_categoricalEquivalences p q hinv)⟩

/-- The shape computed on the geometric basis compares to the original bounded pro-space
through the directed étale shape comparison. -/
def chartShapeIsoBounded :
    HomotopyCategory.mk (toposShape (chartSections I)) ≅
      HomotopyCategory.mk (boundedProVertex (smallAffineTopology K) (smallAffineTerminal K)) :=
  let h := exists_chartShapeTransport K
  let p := h.choose
  letI : IsIso (shapeMap p (chartSections I) (namedEtaleSections K)) :=
    h.choose_spec.2.2.2
  letI := etaleShapeComparison_isIso K
  (asIso (shapeMap p (chartSections I) (namedEtaleSections K))).symm ≪≫
    asIso (HomotopyCategory.homMk (etaleShapeComparison K))

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
