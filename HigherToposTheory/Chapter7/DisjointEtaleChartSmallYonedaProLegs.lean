module

public import HigherToposTheory.Chapter7.DisjointEtaleChartSmallYonedaMate
public import HigherToposTheory.Chapter7.DisjointEtaleLabeledShape
import all HigherToposTheory.Chapter7.DisjointEtaleLabeledShape

/-! The original chart section coordinate detects the labeled Pro(S)
comparison after readback through the fixed chart point comparison. -/

public noncomputable section

open CategoryTheory Opposite SSet
open HigherToposTheory.ToposShape
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

local notation "F" => mapHomotopyCategory spacesToProSpaces

/-- The original labeled inclusion into the discrete corepresenting space. -/
abbrev chartDiscretePointLeg {I : Type u} (i : I) :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶ (HomotopyCategory.mk (spaces.ofKan (discreteKan I))) :=
  homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
    onePointSpace.{u} ⟶ discreteKan I))

/-- Read the image of a labeled Pro(S) leg using the fixed chart point
comparison, its fully faithful represented model, and the literal value lift. -/
def chartProLegReadback {I : Type u}
    (g : HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))) ⟶
      HomotopyCategory.mk (toposShape (chartSections I))) (i : I) :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) ⟶ chartValueLiftFunctor.{u}.obj (HomotopyCategory.mk (spaces.ofKan (discreteKan I))) :=
  let Ff := spacesToProSpaces_isFullyFaithful.ordinary.some
  chartLiftedPointEquiv _
    (Ff.preimage (X := HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}))
      (Y := HomotopyCategory.mk (chartPointColimit I))
      ((F).map (chartDiscretePointLeg i) ≫ g ≫ (chartPointIsoShape I).inv) ≫
      (chartLabeledDiscreteIso I).hom)

set_option backward.isDefEq.respectTransparency false in
/-- Represented precomposition in the chosen Pro(S) comparison reads back
as composition with the actual original labeled inclusion. -/
theorem chartProLegReadback_map {I : Type u} (i : I)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (spaces.ofKan (discreteKan I))) :
    chartProLegReadback ((F).map f ≫ (chartLabeledIsoShape I).hom) i =
      chartLiftedPointEquiv _ (chartDiscretePointLeg i ≫ f) := by
  let Ff := spacesToProSpaces_isFullyFaithful.ordinary.some
  have h :
      (F).map (chartDiscretePointLeg i) ≫
        ((F).map f ≫ (chartLabeledIsoShape I).hom) ≫ (chartPointIsoShape I).inv =
      (F).map (chartDiscretePointLeg i ≫ f ≫ (chartLabeledDiscreteIso I).inv) := by
    simp only [chartLabeledIsoShape, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Functor.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change chartLiftedPointEquiv _ (Ff.preimage _ ≫ (chartLabeledDiscreteIso I).hom) = _
  rw [h, Ff.preimage_map]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The lifted section coordinates of the identity test determine the
original Pro(S) comparison through its fixed chart point model. -/
theorem chartSmallYonedaProLegs_unique (I : Type u)
    (g : HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))) ⟶
      HomotopyCategory.mk (toposShape (chartSections I)))
    (h : ∀ i : I,
      chartProLegReadback g i =
        chartSmallYonedaSectionPoint I (spaces.ofKan (discreteKan I))
          (chartSmallYonedaDiscretePoint I (spaces.ofKan (discreteKan I)) (𝟙 (HomotopyCategory.mk (spaces.ofKan (discreteKan I))))) ≫
          chartValueLiftFunctor.{u}.map (chartSectionProjection i (spaces.ofKan (discreteKan I)))) :
    g = (chartLabeledIsoShape I).hom := by
  apply chartLabeledIsoShape_unique I g
  intro i
  let y := spaces.ofKan (discreteKan I)
  have h₁ := chartSmallYonedaSectionPoint_coordinate i (𝟙 spaces.{u}) y (𝟙 (HomotopyCategory.mk (spaces.ofKan (discreteKan I))))
  have h₂ := chartProLegReadback_map i (𝟙 (HomotopyCategory.mk (spaces.ofKan (discreteKan I))))
  have hid :
      (F).map (𝟙 (HomotopyCategory.mk y)) ≫ (chartLabeledIsoShape I).hom =
        (chartLabeledIsoShape I).hom :=
    (congrArg (· ≫ (chartLabeledIsoShape I).hom) ((F).map_id _)).trans (Category.id_comp _)
  rw [hid] at h₂
  have he := ((h i).trans h₁).trans h₂.symm
  unfold chartProLegReadback at he
  have hp := (chartLiftedPointEquiv y).injective he
  have hq := (cancel_mono (chartLabeledDiscreteIso I).hom).1 hp
  let Ff := spacesToProSpaces_isFullyFaithful.ordinary.some
  have hm := congrArg (F).map hq
  rw [Ff.map_preimage, Ff.map_preimage] at hm
  rw [← chartLabeledIsoShape_point i]
  exact (cancel_mono (chartPointIsoShape I).inv).1 (by simpa only [Category.assoc] using hm)

/-- The fixed labeled comparison reads back to the actual section legs on
every test vertex with finite discrete value. -/
theorem chartLabeledIsoShape_smallYoneda_coordinate {I : Type u} (i : I)

    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (spaces.ofKan (discreteKan I))) :
    chartProLegReadback ((F).map f ≫ (chartLabeledIsoShape I).hom) i =
      chartSmallYonedaSectionPoint I (spaces.ofKan (discreteKan I))
        (chartSmallYonedaDiscretePoint I (spaces.ofKan (discreteKan I)) f) ≫
        chartValueLiftFunctor.{u}.map (chartSectionProjection i (spaces.ofKan (discreteKan I))) := by
  rw [chartProLegReadback_map]
  exact (chartSmallYonedaSectionPoint_coordinate i (𝟙 spaces.{u}) (spaces.ofKan (discreteKan I)) f).symm

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
