module

public import HigherToposTheory.Chapter3.MarkedPresheafPointwiseLimits
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Adjunction

public section

open CategoryTheory Limits Opposite MonoidalCategory SSet
open scoped MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}

private theorem isIso_of_markedComponents
    {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G)
    (h : ∀ b, IsIso (component f b)) : IsIso f := by
  let g := ofMarkedComponents (F := G) (G := F) (fun x ↦ inv (component f x)) (fun x y ↦ by
    apply (cancel_mono (component f x)).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc,
      marked_component_action, ← Category.assoc, ← whiskerLeft_comp, IsIso.inv_hom_id,
      whiskerLeft_id, Category.id_comp])
  have hg (x : B) : component g x = inv (component f x) :=
    component_ofMarkedComponents (F := G) (G := F) _ _ x
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply marked_component_ext
    intro x
    change (evaluate x).map (f ≫ g) = (evaluate x).map (𝟙 F)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (congrArg (component f x ≫ ·) (hg x)).trans (IsIso.hom_inv_id _)
  · apply marked_component_ext
    intro x
    change (evaluate x).map (g ≫ f) = (evaluate x).map (𝟙 G)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (congrArg (· ≫ component f x) (hg x)).trans (IsIso.inv_hom_id _)

private theorem freeMarkedDiagrams_strongGenerator (P : ObjectProperty MarkedSSet.{u})
    (hP : P.IsStrongGenerator) :
    (ObjectProperty.ofObj
      (fun s : B × Subtype P ↦ (freeMarkedEvaluation s.1).obj s.2.val)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro F G f g h
    apply marked_component_ext
    intro x
    apply hP.isSeparating
    intro M hM m
    let adj := freeMarkedEvaluationAdjunction x
    have he := congrArg (adj.homEquiv M G)
      (h _ ⟨(x, ⟨M, hM⟩)⟩ ((adj.homEquiv M F).symm m))
    rw [adj.homEquiv_naturality_right _ f, adj.homEquiv_naturality_right _ g,
      Equiv.apply_symm_apply] at he
    exact he
  · intro F G f hf h
    apply isIso_of_markedComponents
    intro x
    let adj := freeMarkedEvaluationAdjunction x
    have : Mono (component f x) := ⟨fun {M} a b hab ↦ by
      apply (adj.homEquiv M F).symm.injective
      apply (cancel_mono f).1
      rw [← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_right_symm]
      exact congrArg (adj.homEquiv M G).symm hab⟩
    apply hP.isIso_of_mono
    intro M hM m
    obtain ⟨a, ha⟩ := h _ ⟨(x, ⟨M, hM⟩)⟩ ((adj.homEquiv M G).symm m)
    refine ⟨adj.homEquiv M F a, ?_⟩
    have he := congrArg (adj.homEquiv M G) ha
    rw [adj.homEquiv_naturality_right a f, Equiv.apply_symm_apply] at he
    exact he

/-- The original marked enriched diagram category is locally presentable at
the rank of the marked simplicial sets. -/
theorem isCardinalLocallyPresentable_of_markedValues (κ : Cardinal.{u}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable MarkedSSet.{u} κ] :
    IsCardinalLocallyPresentable (MarkedSimplicialPresheafDiagram B) κ := by
  let : HasColimitsOfSize.{u, u} (MarkedSimplicialPresheafDiagram B) :=
    ⟨fun _ _ ↦ hasColimitsOfShape_of_markedValues⟩
  obtain ⟨P, _, hP, hpres⟩ := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator MarkedSSet.{u} κ).1
    inferInstance
  refine (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator
    (MarkedSimplicialPresheafDiagram B) κ).2 ⟨_, inferInstance, freeMarkedDiagrams_strongGenerator P hP, ?_⟩
  rw [ObjectProperty.ofObj_le_iff]
  rintro ⟨x, M, hM⟩
  let : IsCardinalPresentable M κ := hpres M hM
  let : PreservesColimits (evaluate x) := (cofreeMarkedEvaluationAdjunction x).leftAdjoint_preservesColimits
  let : (evaluate x).IsCardinalAccessible κ := ⟨fun _ _ _ ↦ inferInstance⟩
  exact (freeMarkedEvaluationAdjunction x).isCardinalPresentable_leftAdjoint_obj κ M

theorem isLocallyPresentable_of_markedValues [IsLocallyPresentable.{u} MarkedSSet.{u}] :
    IsLocallyPresentable.{u} (MarkedSimplicialPresheafDiagram B) := by
  obtain ⟨κ, hκ, hm⟩ := ‹IsLocallyPresentable.{u} MarkedSSet.{u}›
  exact ⟨κ, hκ, isCardinalLocallyPresentable_of_markedValues κ⟩

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
