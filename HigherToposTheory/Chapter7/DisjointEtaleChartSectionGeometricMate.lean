module

public import HigherToposTheory.Chapter7.DisjointEtaleChartSectionUnit
import all HigherToposTheory.Chapter7.DisjointEtaleChartSectionMate
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.AccessibleLocalizationGenerators
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects

public noncomputable section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

local notation "HG" => SimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex

/-- A representative of the canonical readback to the actual chart point colimit. -/
def chartSectionsUnitReadbackEdge (I : Type u) :
    Edge ((chartSectionsLeft I).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) (chartPointColimit I) :=
  (exists_edge_of_homotopyCategory_hom (chartSectionsUnitReadback I).hom).choose

theorem chartSectionsUnitReadbackEdge_class (I : Type u) :
    homMk (chartSectionsUnitReadbackEdge I) = (chartSectionsUnitReadback I).hom :=
  (exists_edge_of_homotopyCategory_hom (chartSectionsUnitReadback I).hom).choose_spec

/-- The actual enriched map from the point-colimit Hom to the space of
chart-section points, obtained from the coherent unit after the canonical readback. -/
def chartPointSectionGeometricMate (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (vtx spaces.{u} (chartPointColimit I) ⟶[HG] vtx spaces.{u} y) ⟶
      (vtx spaces.{u} (spaces.ofKan onePointSpace.{u}) ⟶[HG]
        vtx spaces.{u} ((chartSectionsFunctor I).app (op ⦋0⦌) y)) :=
  homotopyHomPrecompose (homotopyEnrichmentEdge (chartSectionsUnitReadbackEdge I))
      (vtx spaces.{u} y) ≫ (chartSectionsUnit I).geometricHomMap point y

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary point classes of the actual geometric Hom. -/
def chartHomPointEquiv (x y : spaces.{u} _⦋0⦌) :
    (𝟙_ HG ⟶ (vtx spaces.{u} x ⟶[HG] vtx spaces.{u} y)) ≃
      (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :=
  pointOrdinary x y

/-- On ordinary point classes the enriched map is exactly the native mate,
hence it has the original chart-label coordinates. -/
theorem chartPointSectionGeometricMate_point (I : Type u) (y : spaces.{u} _⦋0⦌)
    (f : HomotopyCategory.mk (chartPointColimit I) ⟶ HomotopyCategory.mk y) :
    chartHomPointEquiv (spaces.ofKan onePointSpace.{u}) ((chartSectionsFunctor I).app (op ⦋0⦌) y)
        ((chartHomPointEquiv (chartPointColimit I) y).symm f ≫ chartPointSectionGeometricMate I y) =
      chartPointSectionMate I y f := by
  unfold chartHomPointEquiv
  rw [chartPointSectionGeometricMate, (chartSectionsUnit I).geometricHomMap_eq, ← Category.assoc,
    ← Category.assoc, pointOrdinary_precompose, pointOrdinary_map, pointOrdinary_precompose,
    Equiv.apply_symm_apply, pointOrdinary_edge, pointOrdinary_edge, chartSectionsUnitReadbackEdge_class]
  exact (chartPointSectionMate_eq_unit I y f).symm

set_option backward.isDefEq.respectTransparency false in
/-- The evaluated mapping-space comparison is an equivalence. Both its
readback precomposition and its adjunction-unit factor are invertible. -/
theorem chartPointSectionGeometricMate_isIso (I : Type u) (y : spaces.{u} _⦋0⦌) :
    IsIso (chartPointSectionGeometricMate I y) := by
  let e := chartSectionsUnitReadbackEdge I
  have hi : IsIso (homMk e) := by
    change IsIso (homMk (chartSectionsUnitReadbackEdge I))
    rw [chartSectionsUnitReadbackEdge_class]
    infer_instance
  have he : IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) := by
    change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))))
    apply isIso_homMk_of_edge_eq e _ _ hi
    exact (Equiv.apply_symm_apply _ _).symm
  have h₁ := (isEquivalenceEdge_representedEdge_iff_isIso_homotopyHomPrecompose e y).1
    (isEquivalenceEdge_representedEdge_of_isEquivalenceEdge y he)
  have h₂ := (chartSectionsUnit I).isIso_geometricHomMap (chartSectionsUnit_isUnit I) point y
  exact IsIso.comp_isIso' h₁ h₂

set_option backward.isDefEq.respectTransparency false in
/-- The actual enriched comparison on the discrete corepresentable gives
the original labeled inclusions after projection in the native chart sections. -/
theorem chartPointSectionGeometricMate_label {I : Type u} (i : I) (y : spaces.{u} _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶ HomotopyCategory.mk y) :
    chartHomPointEquiv (spaces.ofKan onePointSpace.{u}) ((chartSectionsFunctor I).app (op ⦋0⦌) y)
        ((chartHomPointEquiv (chartPointColimit I) y).symm ((chartLabeledDiscreteIso I).hom ≫ f) ≫
          chartPointSectionGeometricMate I y) ≫ chartSectionProjection i y =
      homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
        onePointSpace.{u} ⟶ discreteKan I)) ≫ f := by
  rw [chartPointSectionGeometricMate_point]
  simpa only [chartDiscreteSectionMate, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv,
    Iso.refl_hom, Category.comp_id] using chartDiscreteSectionMate_coordinate i y f

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
