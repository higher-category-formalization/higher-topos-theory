module

public import HigherToposTheory.Chapter6.RealizationConnectivitySpaces
import HigherToposTheory.Chapter6.RealizationConnectivityReduction
public import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit

/-!
# Comparing weighted realization arrows (HTT Lemma 6.5.3.10, pp. 679–680)

The comparison to the ordinary colimit is natural even before imposing
projective cofibrancy. The latter matters for inverting the endpoint maps.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace HigherToposTheory.BisimplicialDiagonal

/-- The weighted map and the ordinary colimit map of the very same transformation. -/
theorem realizationToColimit_natural {F G : Diagram.{u}} (q : F ⟶ G) :
    realizationMap q ≫ realizationToColimit G = realizationToColimit F ≫ colimMap q := by
  unfold realizationToColimit
  rw [← Category.assoc, realizationIso_natural, Category.assoc, Category.assoc]
  congr 1
  exact NatTrans.ext (funext fun n ↦ (NatTrans.congr_app (colimit.ι_map q n) n).symm)

end HigherToposTheory.BisimplicialDiagonal

open LeanFormalizations.Quasicategories MonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory

attribute [local instance] RealizationConnectivity.kanReplacementFunctor_kanComplex

private theorem edge_homotopy {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    AreHomotopic (SSet.yonedaEquiv.symm (spacesEdge f).edge)
      (SSet.yonedaEquiv.symm (spacesEdge g).edge) := by
  let η : 𝟭 SSet.{u} ⟶ kanReplacementFunctor := cgGeometricRealizationAdjunction.unit
  have h₁ : IsIso (toKanHomotopyCategory.map (SSet.ι₁ (X := X))) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_terminalCylinderEndpoint X))
  have h₀ : IsIso (toKanHomotopyCategory.map (SSet.ι₀ (X := X))) := by
    have h : SSet.Homotopy (SSet.ι₀ (X := X)) SSet.ι₁ :=
      simplicialHomotopyOfCylinder (𝟙 _) (Category.comp_id _) (Category.comp_id _)
    rw [map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
      (fun _ _ _ ha ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions ha) h]
    exact h₁
  have aux (i : X ⟶ X ⊗ Δ[1]) (hi : IsIso (toKanHomotopyCategory.map i))
      (a : X ⟶ Y) (ha : i ≫ H.h = a) :=
    areHomotopic_spacesEdge_of_square a (kanReplacementFunctor.map H.h) (i ≫ η.app _) (η.app Y)
      (by rw [Category.assoc, ← η.naturality, Functor.id_map, ← Category.assoc, ha])
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 hi)
        (cgGeometricRealization_unit_weakEquivalence _))
      (cgGeometricRealization_unit_weakEquivalence _)
  exact (aux _ h₀ f H.h₀).trans (aux _ h₁ g H.h₁).symm

/-- A square of Kan arrows commuting only in the geometric localization
still compares the actual edges in the arrow ∞-category. -/
theorem areHomotopic_spacesEdge_of_localized_square {X Y X' Y' : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
    (f : X ⟶ Y) (g : X' ⟶ Y')
    (i : toKanHomotopyCategory.obj X ≅ toKanHomotopyCategory.obj X')
    (j : toKanHomotopyCategory.obj Y ≅ toKanHomotopyCategory.obj Y')
    (h : i.hom ≫ toKanHomotopyCategory.map g = toKanHomotopyCategory.map f ≫ j.hom) :
    AreHomotopic (SSet.yonedaEquiv.symm (spacesEdge f).edge)
      (SSet.yonedaEquiv.symm (spacesEdge g).edge) := by
  obtain ⟨a, ha⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory i.hom
  obtain ⟨b, hb⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory j.hom
  have wa := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map a).2
    (by rw [ha]; infer_instance)
  have wb := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map b).2
    (by rw [hb]; infer_instance)
  obtain ⟨H⟩ := (toKanHomotopyCategory_map_eq_iff_homotopy (f ≫ b) (a ≫ g)).1
    (by rw [Functor.map_comp, Functor.map_comp, ha, hb, h])
  exact (areHomotopic_spacesEdge_of_square f (f ≫ b) (𝟙 _) b (Category.id_comp _)
    (simplicialGeometricWeakEquivalences.id_mem _) wb).trans ((edge_homotopy H).trans
      (areHomotopic_spacesEdge_of_square (a ≫ g) g a (𝟙 _) (Category.comp_id _).symm wa
        (simplicialGeometricWeakEquivalences.id_mem _)))

end HigherToposTheory

namespace HigherToposTheory.BisimplicialDiagonal

open RealizationConnectivity

variable {F G : Diagram.{u}} (q : F ⟶ G) (p : projectiveResolution F ⟶ projectiveResolution G)

/-- Naturality for *any* lift of the given transformation, without requiring
functorial choices of the projective resolutions. -/
theorem weightedGamma_natural (hp : p ≫ projectiveResolutionTo G = projectiveResolutionTo F ≫ q) :
    toKanHomotopyCategory.map (colimMap p) ≫ weightedGamma G =
      weightedGamma F ≫ toKanHomotopyCategory.map (realizationMap q) := by
  have fac (A : Diagram.{u}) :
      toKanHomotopyCategory.map (realizationToColimit (projectiveResolution A)) ≫ weightedGamma A =
        toKanHomotopyCategory.map (realizationMap (projectiveResolutionTo A)) := by
    apply (cancel_mono (toKanHomotopyCategory.map (realizationIso A).hom)).1
    rw [Category.assoc, ← gamma, gamma_fac, realizationToDiagonal, Functor.map_comp]
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (realizationToColimit_projectiveResolution_weak F)
  apply (cancel_epi (toKanHomotopyCategory.map (realizationToColimit (projectiveResolution F)))).1
  rw [← Category.assoc, ← Functor.map_comp, ← realizationToColimit_natural,
    Functor.map_comp, Category.assoc, fac, ← Category.assoc, fac,
    ← Functor.map_comp, ← Functor.map_comp, ← realizationMap_comp, ← realizationMap_comp, hp]

attribute [local instance] kanReplacementFunctor_kanComplex

/-- Compare the actual represented colimit map of the lift with the weighted
edge of the unmodified diagram. Both comparison units are realization–singular. -/
theorem areHomotopic_projectiveColimit_realizationEdge
    (hp : p ≫ projectiveResolutionTo G = projectiveResolutionTo F ≫ q) :
    AreHomotopic (SSet.yonedaEquiv.symm (spacesEdge (kanReplacementFunctor.map (colimMap p))).edge)
      (SSet.yonedaEquiv.symm (realizationEdge q).edge) := by
  let η : 𝟭 SSet.{u} ⟶ kanReplacementFunctor := cgGeometricRealizationAdjunction.unit
  have hη (X : SSet.{u}) : IsIso (toKanHomotopyCategory.map (η.app X)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (cgGeometricRealization_unit_weakEquivalence _)
  have hγ (A : Diagram.{u}) := isIso_weightedGamma A
  let e (A : Diagram.{u}) := (asIso (toKanHomotopyCategory.map
    (η.app (colimit (projectiveResolution A))))).symm ≪≫ asIso (weightedGamma A) ≪≫
      asIso (toKanHomotopyCategory.map (η.app (realization A)))
  apply areHomotopic_spacesEdge_of_localized_square _ _ (e F) (e G)
  apply (cancel_epi (toKanHomotopyCategory.map (η.app (colimit (projectiveResolution F))))).1
  simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
    IsIso.hom_inv_id_assoc]
  have unit_nat {A B : SSet.{u}} (f : A ⟶ B) :
      toKanHomotopyCategory.map (η.app A) ≫ toKanHomotopyCategory.map (kanReplacementFunctor.map f) =
        toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map (η.app B) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← η.naturality, Functor.id_map]
  rw [unit_nat, ← Category.assoc (toKanHomotopyCategory.map (η.app _)), unit_nat,
    Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, ← weightedGamma_natural q p hp,
    Category.assoc]

end HigherToposTheory.BisimplicialDiagonal
