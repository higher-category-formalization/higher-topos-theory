module

public import HigherToposTheory.Chapter4.CatInfinityMarkedSimplicialModel
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
public import HigherToposTheory.Chapter4.ModelCategorySmallDiagramCones

/-!
# Transport of the original model diagrams to Cat∞

Colimits and limits on lifted ordinary nerves of the actual absolute marked
model give the corresponding cones on the supplied small Cat∞ diagrams.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.CatInfinityMarkedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MarkedSSet

local instance : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} :=
  sharpEnrichedOrdinaryCategory

section

variable [ModelCategory MarkedSSet.{u}]
  (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
  (hF : ∀ X : MarkedSSet.{u}, IsFibrant X ↔ X.obj.Quasicategory ∧
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
      e ∈ X.marked ↔ Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct)

include hC hW in
/-- The fixed ambient coherent nerve of the actual absolute marked
simplicial model is a quasicategory. -/
theorem absoluteModelNerve_quasicategory :
    (simplicialNerveFunctor.obj simplicialModel.{u}).Quasicategory := by
  let : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
  exact @bifibrantNerve_quasicategory.{u,u+1,u,0} SharpEnrichment.{u} _
    (inferInstanceAs (ModelCategory MarkedSSet.{u})) sharpEnrichedOrdinaryCategory
    (absoluteMarked_isSimplicialModelCategory hC hW)

include hC hW hF in
/-- A colimit on each ordinary index of the same absolute marked model
supplies a colimit on the original small Cat∞ diagram. -/
theorem exists_small_colimitDiagram_catInfinity_of_absoluteModel
    (h : ∀ (I : Type u) [SmallCategory I]
      (d : (SSet.uliftFunctor.{u+1,u}).obj (nerve I) ⟶ simplicialNerveFunctor.obj simplicialModel.{u}),
      ∃ q : simplicialRightCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve I)) ⟶
          simplicialNerveFunctor.obj simplicialModel.{u},
        simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q)
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ catInfinity.{u}) :
    ∃ q : simplicialRightCone K ⟶ catInfinity.{u},
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q := by
  let : (simplicialNerveFunctor.obj simplicialModel.{u}).Quasicategory :=
    absoluteModelNerve_quasicategory hC hW
  let e := nerveIso hC hF
  exact exists_colimitDiagram_of_categoricalEquivalence
    (SSet.categoricalEquivalences.of_isIso e.inv) p (exists_small_colimitDiagrams_of_liftedNerves h)

include hC hW hF in
/-- The dual ordinary-index comparison supplies a limit on the original
small Cat∞ diagram. -/
theorem exists_small_limitDiagram_catInfinity_of_absoluteModel
    (h : ∀ (I : Type u) [SmallCategory I]
      (d : (SSet.uliftFunctor.{u+1,u}).obj (nerve I) ⟶ simplicialNerveFunctor.obj simplicialModel.{u}),
      ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve I)) ⟶
          simplicialNerveFunctor.obj simplicialModel.{u},
        simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q)
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ catInfinity.{u}) :
    ∃ q : simplicialLeftCone K ⟶ catInfinity.{u},
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q := by
  let : (simplicialNerveFunctor.obj simplicialModel.{u}).Quasicategory :=
    absoluteModelNerve_quasicategory hC hW
  let e := nerveIso hC hF
  exact exists_limitDiagram_of_categoricalEquivalence
    (SSet.categoricalEquivalences.of_isIso e.inv) p (exists_small_limitDiagrams_of_liftedNerves h)

end

end

end HigherToposTheory.CatInfinityMarkedModel
