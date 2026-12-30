module

import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralDiagramEvaluation

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open scoped Simplicial

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe s a h j v

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  (I : SmallSimplicialCategory.{s})
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{s} I A))
  (U : ObjectProperty A)
  (hPU : ∀ (G : P.FullSubcategory) (i : I), U (G.obj.toEnrichedFunctor.obj i))

/-- The original evaluation on diagrams at a fixed original object. -/
def fixedIndexEvaluation (i : I) : EnrichedFunctor SSet.{s} P.FullSubcategory U.FullSubcategory where
  obj F := ⟨F.obj.toEnrichedFunctor.obj i, hPU F i⟩
  map F G := diagramEnrichedHomProjection F.obj.toEnrichedFunctor G.obj.toEnrichedFunctor i
  map_id F := diagram_eId_π F.obj i
  map_comp F G H := diagram_eComp_π F.obj G.obj H.obj i

/-- The component of the original natural transformation is its image under
enriched evaluation at the original index. -/
theorem fixedIndexEvaluation_transformation (i : I)
    {F G : P.FullSubcategory} (p : F.obj ⟶ G.obj) :
    eHomEquiv SSet.{s} p ≫ (fixedIndexEvaluation I P U hPU i).map F G =
      eHomEquiv SSet.{s} (component p i) :=
  diagram_eHomEquiv_π p i

/-- The strict evaluation family at a constant index keeps all original Hom
simplices and agrees with composition by the fixed-index enriched functor. -/
theorem evaluate_constantIndex {J : Type j} [EnrichedCategory SSet.{s} J]
    (α : EnrichedFunctor SSet.{s} J P.FullSubcategory) (i : I) :
    evaluate I P U hPU α (constant SSet.{s} J (ForgetEnrichment.of SSet.{s} i)) =
      α.comp SSet.{s} (fixedIndexEvaluation I P U hPU i) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  rw [evaluate_map_app]
  let G := (α.obj y).obj.toEnrichedFunctor
  let hom := (diagramEnrichedHomProjection (α.obj x).obj.toEnrichedFunctor (α.obj
      y).obj.toEnrichedFunctor i).app d ((α.map x y).app d f)
  let z := (α.obj x).obj.toEnrichedFunctor.obj i
  change (eComp SSet.{s} z (G.obj i) (G.obj i)).app d
      (hom, (G.map i i).app d ((eId SSet.{s} i).app d PUnit.unit)) = hom
  have hi := ConcreteCategory.congr_hom (congr_app (G.map_id i) d) PUnit.unit
  change (G.map i i).app d ((eId SSet.{s} i).app d PUnit.unit) = (eId SSet.{s} (G.obj i)).app d PUnit.unit at hi
  rw [hi]
  exact ConcreteCategory.congr_hom (congr_app (e_comp_id SSet.{s} z (G.obj i)) d) hom

private def evaluationAtVertex {K T : SSet.{v}} (k : K _⦋0⦌) :
    functorSimplicialSet K T ⟶ T :=
  (λ_ _).inv ≫ (SSet.const k : 𝟙_ SSet.{v} ⟶ K) ▷ _ ≫ (ihom.ev K).app T

private theorem nerveConstantSimplex (v : (simplicialNerveFunctor.obj I) _⦋0⦌)
    (d : SimplexCategoryᵒᵖ) :
    (SSet.const v : 𝟙_ SSet.{s} ⟶ simplicialNerveFunctor.obj I).app d PUnit.unit =
      constant SSet.{s} ((cosimplicialThickening.{s}).obj d.unop)
        (ForgetEnrichment.of SSet.{s} (coherentNerveVertexEquiv I v)) := by
  let z : SimplicialThickening (ULift.{s} (Fin 1)) := ⟨ULift.up 0⟩
  let H := cosimplicialThickening.{s}.map (SimplexCategory.const d.unop ⦋0⦌ 0)
  change H.comp SSet.{s} v = _
  rw [coherentNerveVertexEquiv_eval]
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (H.map x y ≫ v.map z z) ≫ 𝟙 _ =
    CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{s} (v.obj z)
  rw [Category.comp_id]
  have hm : H.map x y = CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{s} z :=
    SimplicialThickening.hom_ext_of_subsingleton (i := z) (j := z) _ _
  rw [hm, Category.assoc, v.map_id]

private def fixedIndexNerve (i : I) :
    enrichedNerve P.FullSubcategory ⟶ enrichedNerve U.FullSubcategory where
  app _ := ↾fun α ↦ α.comp SSet.{s} (fixedIndexEvaluation I P U hPU i)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun α ↦
    EnrichedFunctor.comp_assoc (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap) α
      (fixedIndexEvaluation I P U hPU i)

/-- Evaluating the actual restriction at an original vertex is precisely
the nerve of evaluation at that vertex's original enriched label. -/
theorem restriction_evaluateAtVertex {S : SSet.{s}} (w : coherentRealization.obj S ⟶ I)
    (k : S _⦋0⦌) :
    restriction I P U hPU w ≫ evaluationAtVertex.{max a s} (⟨k⟩ : ((SSet.uliftFunctor.{a,s}).obj S) _⦋0⦌) =
      fixedIndexNerve I P U hPU (coherentNerveVertexEquiv I
        ((coherentRealizationAdjunction.homEquiv _ _ w).app _ k)) := by
  let Nw := coherentRealizationAdjunction.homEquiv _ _ w
  let k' : ((SSet.uliftFunctor.{a,s}).obj S) _⦋0⦌ := ⟨k⟩
  change restriction I P U hPU w ≫ (λ_ _).inv ≫ (SSet.const k' : 𝟙_ SSet.{max a s} ⟶ _) ▷ _ ≫
    (ihom.ev _).app _ = _
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← MonoidalClosed.uncurry_eq, uncurry_restriction]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro α
  let v := Nw.app (op ⦋0⦌) k
  have hv := ConcreteCategory.congr_hom (congr_app (SSet.const_comp (X := 𝟙_ SSet.{s}) k Nw) d) PUnit.unit
  change Nw.app d ((SSet.const k : 𝟙_ SSet.{s} ⟶ S).app d PUnit.unit) =
    (SSet.const v : 𝟙_ SSet.{s} ⟶ simplicialNerveFunctor.obj I).app d PUnit.unit at hv
  change evaluate I P U hPU α (Nw.app d ((SSet.const k : 𝟙_ SSet.{s} ⟶ S).app d PUnit.unit)) =
    α.comp SSet.{s} (fixedIndexEvaluation I P U hPU (coherentNerveVertexEquiv I v))
  rw [hv, nerveConstantSimplex]
  exact evaluate_constantIndex I P U hPU α (coherentNerveVertexEquiv I v)

end

end HigherToposTheory.StrictSimplicialDiagrams
