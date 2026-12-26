module

public import HigherToposTheory.Chapter5.SimplicialCoverHomotopyLift
public import HigherToposTheory.Chapter5.WallCoverHomotopyEquivalence
public import HigherToposTheory.Chapter5.WallProjectiveModel

import all HigherToposTheory.Chapter5.SimplicialCoveringHomology

/-!
# Finite domination of normalized covering chains

The actual simplicial homotopy retraction used in HTT Remark 5.4.1.6 induces a
chain homotopy retraction on normalized covering chains. The prism changes the
cover at the endpoint of the section, so the section on chains includes the
inverse of that change-of-cover isomorphism.
-/

public section

open CategoryTheory

universe u

namespace HigherToposTheory

variable {G : Type u} [Group G]

private theorem normalizedCoverMap_id {X : SSet.{u}} (α : X ⟶ BG G) :
    coverNormalizedChainComplexMap (𝟙 X) α = 𝟙 (coverNormalizedChainComplex α) := by
  ext n x
  have h := (SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map_id (simplicialCover α)
  rw [← simplicialCover.map_id α] at h
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) x

private theorem normalizedCoverMap_comp {K Y X : SSet.{u}}
    (i : K ⟶ Y) (r : Y ⟶ X) (α : X ⟶ BG G) :
    coverNormalizedChainComplexMap (i ≫ r) α =
      coverNormalizedChainComplexMap i (r ≫ α) ≫ coverNormalizedChainComplexMap r α := by
  ext n x
  have h := (SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map_comp
    (simplicialCover.map i (r ≫ α)) (simplicialCover.map r α)
  rw [← simplicialCover.map_comp i r α] at h
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) x

/-- A simplicial domination through a geometric weak equivalence into a Kan complex
induces a domination on normalized covering chains. The map back is the actual
cover map of the composite `i ≫ r`. -/
theorem exists_coverNormalizedChainComplex_homotopyDomination
    {K Y X : SSet.{u}} [Y.KanComplex] {i : K ⟶ Y}
    (hi : simplicialGeometricWeakEquivalences i) {s : X ⟶ Y} {r : Y ⟶ X}
    (H : SSet.Homotopy (s ≫ r) (𝟙 X)) (α : X ⟶ BG G) :
    ∃ a : coverNormalizedChainComplex α ⟶ coverNormalizedChainComplex ((i ≫ r) ≫ α),
      Nonempty (Homotopy (a ≫ coverNormalizedChainComplexMap (i ≫ r) α) (𝟙 _)) := by
  obtain ⟨e, he⟩ := exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric hi (r ≫ α)
  let E : coverNormalizedChainComplex ((s ≫ r) ≫ α) ≅ coverNormalizedChainComplex α :=
    coverNormalizedChainComplexHomotopyIso (simplicialCover.homotopyPostcomp H α)
  let a := E.inv ≫ coverNormalizedChainComplexMap s (r ≫ α)
  have hPrism : Homotopy (a ≫ coverNormalizedChainComplexMap r α) (𝟙 _) := by
    have h := (coverNormalizedChainComplexMap_liftHomotopy α H).compLeft E.inv
    change Homotopy (E.inv ≫ coverNormalizedChainComplexMap (s ≫ r) α)
      (E.inv ≫ E.hom ≫ coverNormalizedChainComplexMap (𝟙 X) α) at h
    rw [normalizedCoverMap_id α, Category.comp_id, E.inv_hom_id] at h
    simpa only [a, Category.assoc, normalizedCoverMap_comp] using h
  refine ⟨a ≫ e.inv, ⟨?_⟩⟩
  have hCompare : Homotopy
      ((a ≫ e.inv) ≫ coverNormalizedChainComplexMap (i ≫ r) α)
      (a ≫ coverNormalizedChainComplexMap r α) := by
    simpa only [normalizedCoverMap_comp, ← he, Category.assoc] using
      ((e.homotopyInvHomId.compRightId (coverNormalizedChainComplexMap r α)).compLeft a)
  exact hCompare.trans hPrism

/-- The normalized covering chains of a simplicial set dominated through a finite
simplicial source have a bounded model of finitely generated projective group-ring
modules, with an actual chain homotopy equivalence to the original chains. -/
theorem exists_projective_normalizedCover_model_of_simplicial_domination
    {K Y X : SSet.{u}} [K.Finite] [Y.KanComplex] {i : K ⟶ Y}
    (hi : simplicialGeometricWeakEquivalences i) {s : X ⟶ Y} {r : Y ⟶ X}
    (H : SSet.Homotopy (s ≫ r) (𝟙 X)) (α : X ⟶ BG G) :
    ∃ (P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ) (N : ℕ),
      Nonempty (HomotopyEquiv P (coverNormalizedChainComplex α)) ∧
      (∀ n, Module.Finite (MonoidAlgebra ℤ G) (P.X n)) ∧
      (∀ n, Module.Projective (MonoidAlgebra ℤ G) (P.X n)) ∧
      (∀ n ≥ N, Subsingleton (P.X n)) := by
  obtain ⟨a, ⟨h⟩⟩ := exists_coverNormalizedChainComplex_homotopyDomination hi H α
  obtain ⟨d, hd⟩ := SSet.hasDimensionLT_of_finite (X := K)
  let := hd
  obtain ⟨P, ⟨e⟩, hfinite, hproj, hbound⟩ :=
    exists_finite_projective_model_of_homotopy_domination d
      a (coverNormalizedChainComplexMap (i ≫ r) α) h
      (fun n hn ↦ coverNormalizedChainComplex_subsingleton_of_hasDimensionLT
        ((i ≫ r) ≫ α) d n hn.le)
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  exact ⟨P, d + 2, ⟨e.symm⟩, hfinite, hproj, fun n hn ↦ hbound n (by omega)⟩

end HigherToposTheory
