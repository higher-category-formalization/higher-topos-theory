module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import LeanFormalizations.Quasicategories.FilteredColimitKanReplacement
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences

/-!
# Filtered colimits of geometric weak equivalences

The functorial Kan replacement that preserves filtered colimits reduces the
geometric weak equivalence test to homotopy equivalences of Kan complexes. This
proves the filtered-colimit step for simplicial sets used in [HTT Proposition
A.3.2.4, p. 860](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=878) and
[HTT Lemma 5.4.5.6, p. 437](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=455)
in the April 2017 edition.
-/

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

variable {J : Type u} [SmallCategory J] {F G : J ⥤ SSet.{u}}

/-- The induced colimit of the replacement units has the original legs followed by
the corresponding stage units and replacement colimit legs. -/
@[reassoc]
theorem ι_colimMap_filteredColimitKanReplacementUnit (F : J ⥤ SSet.{u}) (j : J) :
    colimit.ι F j ≫ colimMap (Functor.whiskerLeft F filteredColimitKanReplacementUnit) =
      filteredColimitKanReplacementUnit.app (F.obj j) ≫
        colimit.ι (F ⋙ filteredColimitKanReplacement) j :=
  ι_colimMap _ j

/-- The comparison square uses the actual colimit maps of the original and
replacement diagrams and the colimit of the units on each side. -/
@[reassoc]
theorem colimMap_filteredColimitKanReplacementUnit_naturality (τ : F ⟶ G) :
    colimMap τ ≫ colimMap (Functor.whiskerLeft G filteredColimitKanReplacementUnit) =
      colimMap (Functor.whiskerLeft F filteredColimitKanReplacementUnit) ≫
        colimMap (Functor.whiskerRight τ filteredColimitKanReplacement) := by
  apply colimit.hom_ext
  intro j
  simp only [ι_colimMap_assoc, ι_colimMap, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ colimit.ι (G ⋙ filteredColimitKanReplacement) j)
    (filteredColimitKanReplacementUnit.naturality (τ.app j))

private theorem isIso_toKanHomotopyCategory_map_colimMap_unit [IsFiltered J]
    (F : J ⥤ SSet.{u}) :
    IsIso (toKanHomotopyCategory.map
      (colimMap (Functor.whiskerLeft F filteredColimitKanReplacementUnit))) := by
  let := preservesColimitsOfShape_filteredColimitKanReplacement (J := J)
  have h : colimMap (Functor.whiskerLeft F filteredColimitKanReplacementUnit) =
      filteredColimitKanReplacementUnit.app (colimit F) ≫
        (preservesColimitIso filteredColimitKanReplacement F).hom := by
    apply colimit.hom_ext
    intro j
    change colimit.ι F j ≫ _ = colimit.ι F j ≫ _
    have hj : colimit.ι F j ≫ filteredColimitKanReplacementUnit.app (colimit F) =
        filteredColimitKanReplacementUnit.app (F.obj j) ≫
          filteredColimitKanReplacement.map (colimit.ι F j) :=
      filteredColimitKanReplacementUnit.naturality (colimit.ι F j)
    rw [ι_colimMap_filteredColimitKanReplacementUnit, ← Category.assoc, hj,
      Category.assoc, ι_preservesColimitIso_hom]
  let := isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    (anodyneExtensions_filteredColimitKanReplacementUnit (colimit F))
  rw [h, Functor.map_comp]
  infer_instance

/-- A pointwise geometric weak equivalence of small filtered diagrams of simplicial
sets induces a geometric weak equivalence on their actual colimit map. -/
theorem simplicialGeometricWeakEquivalences_colimMap_of_filtered [IsFiltered J] (τ : F ⟶ G)
    (hτ : ∀ j, simplicialGeometricWeakEquivalences (τ.app j)) :
    simplicialGeometricWeakEquivalences (colimMap τ) := by
  let R := filteredColimitKanReplacement.{u}
  let ρ := Functor.whiskerRight τ R
  have hF (j : J) := kanComplex_filteredColimitKanReplacement (F.obj j)
  have hG (j : J) := kanComplex_filteredColimitKanReplacement (G.obj j)
  have hρ : HasSimplicialHomotopyInverse (colimMap ρ) :=
    hasSimplicialHomotopyInverse_colimMap_of_filtered ρ hF hG (fun j ↦ by
      let := hF j
      let := hG j
      apply (isIso_toKanHomotopyCategory_map_iff_of_kan (R.map (τ.app j))).1
      let := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ (hτ j)
      let := isIso_toKanHomotopyCategory_map_of_anodyneExtensions
        (anodyneExtensions_filteredColimitKanReplacementUnit (F.obj j))
      let := isIso_toKanHomotopyCategory_map_of_anodyneExtensions
        (anodyneExtensions_filteredColimitKanReplacementUnit (G.obj j))
      have h := filteredColimitKanReplacementUnit.naturality (τ.app j)
      have : IsIso (toKanHomotopyCategory.map
          (filteredColimitKanReplacementUnit.app (F.obj j)) ≫
            toKanHomotopyCategory.map (R.map (τ.app j))) := by
        rw [← Functor.map_comp, ← h, Functor.id_map, Functor.map_comp]
        infer_instance
      exact IsIso.of_isIso_comp_left
        (toKanHomotopyCategory.map (filteredColimitKanReplacementUnit.app (F.obj j))) _)
  let := kanComplex_colimit_of_filtered (F ⋙ R) hF
  let := kanComplex_colimit_of_filtered (G ⋙ R) hG
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan (colimMap ρ)).2 hρ
  let := isIso_toKanHomotopyCategory_map_colimMap_unit F
  let := isIso_toKanHomotopyCategory_map_colimMap_unit G
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  have : IsIso (toKanHomotopyCategory.map (colimMap τ) ≫ toKanHomotopyCategory.map
      (colimMap (Functor.whiskerLeft G filteredColimitKanReplacementUnit))) := by
    rw [← Functor.map_comp, colimMap_filteredColimitKanReplacementUnit_naturality, Functor.map_comp]
    exact IsIso.comp_isIso' inferInstance inferInstance
  exact IsIso.of_isIso_comp_right _
    (toKanHomotopyCategory.map (colimMap (Functor.whiskerLeft G filteredColimitKanReplacementUnit)))

/-- The filtered colimit comparison is inverted by Kan localization for any actual
colimit cocones and any map satisfying their leg equations. -/
theorem isIso_toKanHomotopyCategory_map_of_filtered_isColimit [IsFiltered J] (τ : F ⟶ G)
    {s : Cocone F} {t : Cocone G} (hs : IsColimit s) (ht : IsColimit t) (g : s.pt ⟶ t.pt)
    (hg : ∀ j, s.ι.app j ≫ g = τ.app j ≫ t.ι.app j)
    (hτ : ∀ j, IsIso (toKanHomotopyCategory.map (τ.app j))) :
    IsIso (toKanHomotopyCategory.map g) := by
  let eS := (colimit.isColimit F).coconePointUniqueUpToIso hs
  let eT := (colimit.isColimit G).coconePointUniqueUpToIso ht
  have he : eS.hom ≫ g = colimMap τ ≫ eT.hom := by
    apply colimit.hom_ext
    intro j
    have hS : colimit.ι F j ≫ eS.hom = s.ι.app j :=
      (colimit.isColimit F).comp_coconePointUniqueUpToIso_hom hs j
    have hT : colimit.ι G j ≫ eT.hom = t.ι.app j :=
      (colimit.isColimit G).comp_coconePointUniqueUpToIso_hom ht j
    rw [← Category.assoc, hS, hg, ι_colimMap_assoc, hT]
  let := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_colimMap_of_filtered τ
      (fun j ↦ simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ (hτ j)))
  have : IsIso (toKanHomotopyCategory.map eS.hom ≫ toKanHomotopyCategory.map g) := by
    rw [← Functor.map_comp, he, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map eS.hom) _

end HigherToposTheory
