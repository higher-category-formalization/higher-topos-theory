module

import HigherToposTheory.Chapter1.EnrichedPresheafEmbedding

/-! Narrow-import regression test for
`HigherToposTheory.Chapter1.EnrichedPresheafEmbedding` (HTT Remark 1.2.6.2, Hub `#3804`). -/

open CategoryTheory EnrichedCategory HomotopicalAlgebra MonoidalCategory SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.EnrichedPresheafEmbedding HigherToposTheory.SimplicialPresheafDiagram

universe u

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

/-- Multi-step narrow-import check 1: the mounted projective Kan–Quillen model structure on
`SimplicialPresheafDiagram B` makes every representable `representableDiagram B a` cofibrant, and
fibrant whenever every hom simplicial set into `a` is a Kan complex. -/
example (B : SmallSimplicialCategory.{u}) (a : B)
    (hKan : ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex) :
    ∃ M : ModelCategory (SimplicialPresheafDiagram B), letI := M
      IsCofibrant (representableDiagram B a) ∧ IsFibrant (representableDiagram B a) := by
  obtain ⟨M, hC, _, hF⟩ := exists_projectiveModelCategory B
  let := M
  exact ⟨M, isCofibrant_representableDiagram_of_projectiveModel B hC a,
    (isFibrant_representableDiagram_iff_of_projectiveModel B hF a).2 hKan⟩

set_option backward.isDefEq.respectTransparency false in
/-- Multi-step narrow-import check 2: chaining the enriched Yoneda projection, composition, and
vertical-composition projection laws recovers curried enriched associativity directly from the
mounted Book end `diagramEnrichedHom`. -/
example (B : SmallSimplicialCategory.{u}) (a b c x : B) :
    eComp SSet.{u} a b c ≫ MonoidalClosed.curry (eComp SSet.{u} x a c) =
      (MonoidalClosed.curry (eComp SSet.{u} x a b) ⊗ₘ
          MonoidalClosed.curry (eComp SSet.{u} x b c)) ≫
        eComp SSet.{u} (x ⟶[SSet.{u}] a) (x ⟶[SSet.{u}] b) (x ⟶[SSet.{u}] c) := by
  calc
    eComp SSet.{u} a b c ≫ MonoidalClosed.curry (eComp SSet.{u} x a c)
      = (eComp SSet.{u} a b c ≫ (representableDiagramEnrichedHomIso B a c).inv) ≫
          diagramEnrichedHomProjection (representablePresheaf B a) (representablePresheaf B c)
            (Opposite.op x) := by
        rw [Category.assoc, representableDiagramEnrichedHomIso_inv_projection]
    _ = ((representableDiagramEnrichedHomIso B a b).inv ⊗ₘ
            (representableDiagramEnrichedHomIso B b c).inv) ≫
          diagramEnrichedComp B (representablePresheaf B a)
            (representablePresheaf B b) (representablePresheaf B c) ≫
          diagramEnrichedHomProjection (representablePresheaf B a) (representablePresheaf B c)
            (Opposite.op x) := by
        rw [representableDiagramEnrichedHomIso_inv_comp, Category.assoc]
    _ = (MonoidalClosed.curry (eComp SSet.{u} x a b) ⊗ₘ
            MonoidalClosed.curry (eComp SSet.{u} x b c)) ≫
          eComp SSet.{u} (x ⟶[SSet.{u}] a) (x ⟶[SSet.{u}] b) (x ⟶[SSet.{u}] c) := by
        rw [diagramEnrichedComp_projection, tensorHom_comp_tensorHom_assoc,
          representableDiagramEnrichedHomIso_inv_projection,
          representableDiagramEnrichedHomIso_inv_projection]
        rfl

example : List Lean.Name := [
  ``HigherToposTheory.EnrichedPresheafEmbedding.representablePresheaf,
  ``HigherToposTheory.EnrichedPresheafEmbedding.representableDiagram,
  ``HigherToposTheory.EnrichedPresheafEmbedding.representablePresheaf_action,
  ``HigherToposTheory.EnrichedPresheafEmbedding.representableGradedNatTransEquiv,
  ``HigherToposTheory.EnrichedPresheafEmbedding.representableEnrichedNatTransYonedaIso,
  ``HigherToposTheory.EnrichedPresheafEmbedding.diagramEnrichedHomRepresents,
  ``HigherToposTheory.EnrichedPresheafEmbedding.representableDiagramEnrichedHomIso,
  ``HigherToposTheory.EnrichedPresheafEmbedding.diagramEnrichedHom_ext,
  ``HigherToposTheory.EnrichedPresheafEmbedding.representableDiagramEnrichedHomIso_inv_projection,
  ``HigherToposTheory.EnrichedPresheafEmbedding.diagramEnrichedId,
  ``HigherToposTheory.EnrichedPresheafEmbedding.diagramEnrichedId_projection,
  ``HigherToposTheory.EnrichedPresheafEmbedding.diagramEnrichedComp,
  ``HigherToposTheory.EnrichedPresheafEmbedding.diagramEnrichedComp_projection,
  ``HigherToposTheory.EnrichedPresheafEmbedding.representableDiagramEnrichedHomIso_inv_id,
  ``HigherToposTheory.EnrichedPresheafEmbedding.representableDiagramEnrichedHomIso_inv_comp,
  ``HigherToposTheory.EnrichedPresheafEmbedding.fromRepresentablePoint,
  ``HigherToposTheory.EnrichedPresheafEmbedding.fromRepresentablePoint_component_app,
  ``HigherToposTheory.EnrichedPresheafEmbedding.representableDiagramHomEquiv,
  ``HigherToposTheory.EnrichedPresheafEmbedding.representableDiagram_extension,
  ``HigherToposTheory.EnrichedPresheafEmbedding.representableDiagram_llp,
  ``HigherToposTheory.EnrichedPresheafEmbedding.projectiveCofibrations_initial_to_representableDiagram,
  ``HigherToposTheory.EnrichedPresheafEmbedding.isCofibrant_representableDiagram_of_projectiveModel,
  ``HigherToposTheory.EnrichedPresheafEmbedding.isFibrant_representableDiagram_iff_of_projectiveModel]

end
