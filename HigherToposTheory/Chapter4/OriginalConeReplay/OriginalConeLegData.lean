module

import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeRepresentableYoneda
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativePresheafEvaluation
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalRepresentableDiagram

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.NativeCoherentOpposite (O opHom)
open HigherToposTheory.SimplicialPresheaf (nativeYoneda)
open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open scoped Simplicial

namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

universe u

local instance (priority := 2000) coneKanOrdinaryEnrichment :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) coneKanEnrichment :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}
  (c : StrictEnrichedCocone F)

local notation "B" => EnrichedCat.of SSet C
local notation "J" => EnrichedCat.of SSet I
local notation "Psh" => StrictEnrichedCocone.Presheaves (O B)
local notation "Diagrams" => EnrichedFunctorCategory SSet Iᵒᵖ Psh

private abbrev apexRepresentable : Psh := of (coneCovariantRepresentable (C := B) c.pt)

private abbrev legPoint (i : Iᵒᵖ) :
    𝟙_ SSet.{u} ⟶ (c.apexRepresentable ⟶[SSet.{u}] (covariantRepresentableDiagram (F := F)).toEnrichedFunctor.obj i) :=
  c.leg i.unop ≫ (nativeYoneda (O B)).map (op c.pt) (op (F.obj i.unop))

private theorem legPoint_naturality (i j : Iᵒᵖ) :
    (c.legPoint i ⊗ₘ (covariantRepresentableDiagram (F := F)).toEnrichedFunctor.map i j) ≫
       eComp SSet.{u} c.apexRepresentable ((covariantRepresentableDiagram (F := F)).toEnrichedFunctor.obj i)
         ((covariantRepresentableDiagram (F := F)).toEnrichedFunctor.obj j) =
      CartesianMonoidalCategory.toUnit _ ≫ c.legPoint j := by
  let Y := nativeYoneda (O B)
  have hop := tensorHom_eComp_op_eq SSet.{u} (C := C) (x := op (F.obj j.unop))
    (y := op (F.obj i.unop)) (z := op c.pt) (c.leg i.unop) (F.map j.unop i.unop)
  have hc :
      (c.leg i.unop ⊗ₘ F.map j.unop i.unop) ≫
          eComp SSet.{u} (op c.pt) (op (F.obj i.unop)) (op (F.obj j.unop)) =
        CartesianMonoidalCategory.toUnit _ ≫ c.leg j.unop := by
    rw [hop, c.compatibility, CartesianMonoidalCategory.comp_toUnit_assoc]
  change ((c.leg i.unop ≫ Y.map (op c.pt) (op (F.obj i.unop))) ⊗ₘ
      (F.map j.unop i.unop ≫ Y.map (op (F.obj i.unop)) (op (F.obj j.unop)))) ≫
      eComp SSet.{u} (Y.obj (op c.pt)) (Y.obj (op (F.obj i.unop))) (Y.obj (op (F.obj j.unop))) =
    CartesianMonoidalCategory.toUnit (𝟙_ SSet.{u} ⊗ (j.unop ⟶[SSet.{u}] i.unop)) ≫ c.leg j.unop ≫ Y.map (op c.pt) (op (F.obj j.unop))
  calc
    _ = ((c.leg i.unop ⊗ₘ F.map j.unop i.unop) ≫
        eComp SSet.{u} (op c.pt) (op (F.obj i.unop)) (op (F.obj j.unop))) ≫
      Y.map (op c.pt) (op (F.obj j.unop)) := by
        rw [Category.assoc, Y.map_comp, tensorHom_comp_tensorHom_assoc]
    _ = _ := by rw [hc, Category.assoc]

private theorem eId_comp_whiskerLeft {E : Type (u+1)} [Category.{u} E]
    [EnrichedOrdinaryCategory SSet.{u} E] {a b : E} (g : a ⟶ b) :
    eId SSet.{u} a ≫ eHomWhiskerLeft SSet.{u} a g = eHomEquiv SSet.{u} g := by
  unfold eHomWhiskerLeft
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, ← unitors_inv_equal,
    ← eHomEquiv_id, ← eHomEquiv_comp, Category.id_comp]

private def fromDiagonalPoints {D : Type u} [EnrichedCategory SSet.{u} D]
    {E : Type (u+1)} [Category.{u} E] [EnrichedOrdinaryCategory SSet.{u} E]
    (A : E) (G : EnrichedFunctorCategory SSet.{u} D E)
    (p : ∀ i, 𝟙_ SSet.{u} ⟶ (A ⟶[SSet.{u}] G.toEnrichedFunctor.obj i))
    (hp : ∀ i j, (p i ⊗ₘ G.toEnrichedFunctor.map i j) ≫ eComp SSet.{u} A (G.toEnrichedFunctor.obj i) (G.toEnrichedFunctor.obj j) =
      CartesianMonoidalCategory.toUnit _ ≫ p j) :
    of (constant SSet.{u} D A) ⟶ G :=
  homOfOrdinaryComponents (F := of (constant SSet.{u} D A)) (G := G)
    (fun i ↦ (eHomEquiv SSet.{u}).symm (p i)) (fun i j ↦ by
      change (CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} (𝟙 A)) ≫
          eHomWhiskerLeft SSet.{u} A ((eHomEquiv SSet.{u}).symm (p j)) =
        G.toEnrichedFunctor.map i j ≫ eHomWhiskerRight SSet.{u} ((eHomEquiv SSet.{u}).symm (p i)) (G.toEnrichedFunctor.obj j)
      rw [Category.assoc, eHomEquiv_id, eId_comp_whiskerLeft, Equiv.apply_symm_apply]
      change CartesianMonoidalCategory.toUnit _ ≫ p j =
        G.toEnrichedFunctor.map i j ≫ (λ_ (G.toEnrichedFunctor.obj i ⟶[SSet.{u}] G.toEnrichedFunctor.obj j)).inv ≫
          eHomEquiv SSet.{u} ((eHomEquiv SSet.{u}).symm (p i)) ▷ _ ≫ eComp SSet.{u} A (G.toEnrichedFunctor.obj i) (G.toEnrichedFunctor.obj j)
      rw [Equiv.apply_symm_apply, leftUnitor_inv_naturality_assoc]
      change CartesianMonoidalCategory.toUnit _ ≫ p j = (λ_ _).inv ≫
        (𝟙_ SSet.{u} ◁ G.toEnrichedFunctor.map i j ≫ p i ▷ _) ≫ eComp SSet.{u} A (G.toEnrichedFunctor.obj i) (G.toEnrichedFunctor.obj j)
      rw [← tensorHom_def', hp i j, CartesianMonoidalCategory.comp_toUnit_assoc])

private theorem fromDiagonalPoints_component {D : Type u} [EnrichedCategory SSet.{u} D]
    {E : Type (u+1)} [Category.{u} E] [EnrichedOrdinaryCategory SSet.{u} E]
    (A : E) (G : EnrichedFunctorCategory SSet.{u} D E)
    (p : ∀ i, 𝟙_ SSet.{u} ⟶ (A ⟶[SSet.{u}] G.toEnrichedFunctor.obj i)) (hp) (i : D) :
    component (fromDiagonalPoints A G p hp) i = (eHomEquiv SSet.{u}).symm (p i) :=
  component_homOfOrdinaryComponents _ _ i

end

end HigherToposTheory.StrictEnrichedCocone
