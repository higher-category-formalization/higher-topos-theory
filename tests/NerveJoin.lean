import HigherToposTheory

/-! Nerve comparisons in HTT §1.2.8, p. 41, through the public Book import. -/

open CategoryTheory EnrichedCategory HigherToposTheory
open LeanFormalizations.Quasicategories (EnrichedJoin)
open scoped CategoryTheory.Prod

universe u v

noncomputable section

-- In ordinary categories the canonical comparison identifies both inclusions.
example (C D : Type u) [Category.{v} C] [Category.{v} D] :
    simplicialJoinInl _ _ ≫ (nerveJoinIso C D).inv = nerveMap (Join.inclLeft C D) ∧
    simplicialJoinInr _ _ ≫ (nerveJoinIso C D).inv = nerveMap (Join.inclRight C D) :=
  ⟨LeanFormalizations.Quasicategories.nerveJoinIso_inl C D,
    LeanFormalizations.Quasicategories.nerveJoinIso_inr C D⟩

-- The bundled case uses the very nerve that is right adjoint to coherent realization.
example (C D : SmallSimplicialCategory.{u}) :
    simplicialNerveFunctor.obj (simplicialCategoryJoin C D) ≅
      simplicialJoin (simplicialNerveFunctor.obj C) (simplicialNerveFunctor.obj D) :=
  simplicialNerveJoinIso (ForgetEnrichment SSet.{u} C) (ForgetEnrichment SSet.{u} D)

example (C D : SmallSimplicialCategory.{u}) :
    simplicialJoinInl _ _ ≫ (simplicialNerveJoinIso
      (ForgetEnrichment SSet.{u} C) (ForgetEnrichment SSet.{u} D)).inv =
    simplicialNerveFunctor.map (X := C) (Y := simplicialCategoryJoin C D)
      (EnrichedJoin.inclLeft SSet.{u} C D) :=
  LeanFormalizations.Quasicategories.simplicialNerveJoinIso_inl
    (ForgetEnrichment SSet.{u} C) (ForgetEnrichment SSet.{u} D)

example (C D : SmallSimplicialCategory.{u}) :
    simplicialJoinInr _ _ ≫ (simplicialNerveJoinIso
      (ForgetEnrichment SSet.{u} C) (ForgetEnrichment SSet.{u} D)).inv =
    simplicialNerveFunctor.map (X := D) (Y := simplicialCategoryJoin C D)
      (EnrichedJoin.inclRight SSet.{u} C D) :=
  LeanFormalizations.Quasicategories.simplicialNerveJoinIso_inr
    (ForgetEnrichment SSet.{u} C) (ForgetEnrichment SSet.{u} D)

-- The two universes are independent, even for the functorial comparison.
example {C D E F : TopologicalCategory.{u, v}} (f : C ⟶ E) (g : D ⟶ F) :
    topologicalNerveFunctor.map (topologicalJoinBifunctor.map (f ×ₘ g)) ≫
        (topologicalNerveJoinIso E F).hom =
      (topologicalNerveJoinIso C D).hom ≫
        simplicialJoinBifunctor.map (topologicalNerveFunctor.map f ×ₘ topologicalNerveFunctor.map g) :=
  topologicalNerveJoinIso_naturality f g

example (C D : TopologicalCategory.{u, v}) :
    simplicialJoinInl _ _ ≫ (topologicalNerveJoinIso C D).inv =
      topologicalNerveFunctor.map (topologicalJoinInl C D) ∧
    simplicialJoinInr _ _ ≫ (topologicalNerveJoinIso C D).inv =
      topologicalNerveFunctor.map (topologicalJoinInr C D) :=
  ⟨topologicalNerveJoinIso_inl C D, topologicalNerveJoinIso_inr C D⟩

example (C D : TopologicalCategory.{u, v}) (c : C) (d : D) :
    Limits.IsInitial (cgSingular.obj
      ((topologicalJoinInr C D).obj d ⟶[CompactlyGeneratedWeakHausdorff.{u}]
        (topologicalJoinInl C D).obj c)) :=
  cgSingularIsInitial _ ((topologicalJoinPresentation C D).backward d c)

-- Concrete cases with the hom universe strictly above the object universe.
private def indiscreteCG (A : Type) : TopologicalCategory.{1, 0} where
  Obj := A
  enrichment :=
    { Hom := fun _ _ ↦ cgPoint
      id := fun _ ↦ cgPointIsTerminal.from _
      comp := fun _ _ _ ↦ cgPointIsTerminal.from _
      id_comp := fun _ _ ↦ cgPointIsTerminal.hom_ext _ _
      comp_id := fun _ _ ↦ cgPointIsTerminal.hom_ext _ _
      assoc := fun _ _ _ _ ↦ cgPointIsTerminal.hom_ext _ _ }

example : topologicalNerve (topologicalJoin (indiscreteCG Empty) (indiscreteCG Bool)) ≅
    simplicialJoin (topologicalNerve (indiscreteCG Empty)) (topologicalNerve (indiscreteCG Bool)) :=
  topologicalNerveJoinIso _ _

example : topologicalNerve (topologicalJoin (indiscreteCG Bool) (indiscreteCG Bool)) ≅
    simplicialJoin (topologicalNerve (indiscreteCG Bool)) (topologicalNerve (indiscreteCG Bool)) :=
  topologicalNerveJoinIso _ _

end
