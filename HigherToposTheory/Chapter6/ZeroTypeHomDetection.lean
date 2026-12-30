module

public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
public import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.LowKanTruncation
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents

/-!
# Joint detection for derived Homs into zero-types

For the relative zero-truncation test of HTT 6.5.3.10, joint injectivity on
components suffices for joint monicity on the actual enriched Homs. We use
both natural comparison maps from Book right mapping spaces and the genuine
weak equivalence to the constant simplicial set of components.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "H" => SimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex

private theorem localized_zero_hom_ext {X Y : SSet.{u}} [Y.KanComplex]
    (ht : IsHomotopyTruncated 0 Y) {I : Type v} {Z : I → SSet.{u}}
    (m : ∀ i, Y ⟶ Z i)
    (hm : ∀ a b : π₀ Y, (∀ i, mapπ₀ (m i) a = mapπ₀ (m i) b) → a = b)
    (f g : (Q).obj X ⟶ (Q).obj Y)
    (h : ∀ i, f ≫ (Q).map (m i) = g ≫ (Q).map (m i)) : f = g := by
  obtain ⟨a, rfl⟩ := surjective_map_into_kan_of_geometric_localization Q f
  obtain ⟨b, rfl⟩ := surjective_map_into_kan_of_geometric_localization Q g
  have hc (x : X _⦋0⦌) : π₀.mk (a.app _ x) = π₀.mk (b.app _ x) := by
    apply hm
    intro i
    have hi := h i
    rw [← Functor.map_comp, ← Functor.map_comp] at hi
    have e := AreEqualizedByLocalization.mk simplicialGeometricWeakEquivalences _ _ Q hi
    have q := e.map_eq_of_isInvertedBy π₀Functor simplicialGeometricWeakEquivalences_invertedBy_components
    exact CategoryTheory.congr_fun q (π₀.mk x)
  have he : a ≫ componentLabel Y = b ≫ componentLabel Y := by
    ext n σ
    change π₀.mk (Y.map (⦋0⦌.const n.unop 0).op (a.app n σ)) =
      π₀.mk (Y.map (⦋0⦌.const n.unop 0).op (b.app n σ))
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact hc _
  let : IsIso ((Q).map (componentLabel Y)) := Localization.inverts Q
    simplicialGeometricWeakEquivalences _ (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (isHomotopyTruncated_zero_iff_componentLabel.1 ht))
  apply (cancel_mono ((Q).map (componentLabel Y))).1
  rw [← Functor.map_comp, ← Functor.map_comp, he]

private def rightHomIso {D : SSet.{u}} [D.Quasicategory] (a w : D _⦋0⦌) :
    (Q).obj (rightMappingSpace a w) ≅ (vtx D a ⟶[H] vtx D w) :=
  (Q).mapIso (rightMappingSpaceIso a w) ≪≫ rightMappingSpaceHomotopyIso a w

private theorem rightHomIso_naturality {D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]
    (F : D ⟶ E) (a w : D _⦋0⦌) :
    (Q).map (rightMappingSpaceMap F a w) ≫
      (rightHomIso (F.app _ a) (F.app _ w)).hom =
    (rightHomIso a w).hom ≫ homotopyHomMap F (x := a) (y := w) rfl rfl := by
  simp only [rightHomIso, Iso.trans_hom, Functor.mapIso_hom, ← Functor.map_comp_assoc,
    rightMappingSpaceIso_naturality, Functor.map_comp, Category.assoc,
    rightMappingSpaceHomotopyIso_naturality]

/-- Detection of components by the specified functors implies joint monicity
on derived Homs into a zero-truncated object, with arbitrary probe. -/
theorem homotopyHomMap_jointly_monic_of_components {D : SSet.{u}} [D.Quasicategory]
    {I : Type v} {E : I → SSet.{u}} [∀ i, (E i).Quasicategory] (F : ∀ i, D ⟶ E i)
    (a w : D _⦋0⦌) (hw : IsTruncatedObject 0 w)
    (hm : ∀ s t : π₀ (rightMappingSpace a w),
      (∀ i, mapπ₀ (rightMappingSpaceMap (F i) a w) s =
        mapπ₀ (rightMappingSpaceMap (F i) a w) t) → s = t)
    {X : SSet.{u}} (f g : (Q).obj X ⟶ (vtx D a ⟶[H] vtx D w))
    (h : ∀ i, let m := homotopyHomMap (F i) (x := a) (y := w) rfl rfl
              f ≫ m = g ≫ m) : f = g := by
  apply (cancel_mono (rightHomIso a w).inv).1
  let := rightMappingSpace_kanComplex a w
  apply localized_zero_hom_ext (hw a) (fun i ↦ rightMappingSpaceMap (F i) a w) hm
  intro i
  apply (cancel_mono (rightHomIso ((F i).app _ a) ((F i).app _ w)).hom).1
  simp only [Category.assoc, rightHomIso_naturality, Iso.inv_hom_id_assoc]
  exact h i

end

end HigherToposTheory
