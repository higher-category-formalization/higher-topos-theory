module

public import HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)

/-- Forget the factorization data, retaining the original label in the given degree. -/
def barEvaluationLabels (d : SimplexCategoryᵒᵖ) :
    MarkedBarEvaluationCategory F x d ⥤ degreeCat B d :=
  Sigma.desc fun _ ↦ {
    obj a := a.label
    map f := f.val
    map_id _ := rfl
    map_comp _ _ := rfl }

private instance (d : SimplexCategoryᵒᵖ) : (barEvaluationLabels F x d).Faithful where
  map_injective {a b} f g h := by
    rcases a with ⟨v, a⟩
    rcases b with ⟨w, b⟩
    change Sigma.SigmaHom (⟨v, a⟩ : MarkedBarEvaluationCategory F x d) ⟨w, b⟩ at f g
    cases f with
    | @mk v a b f =>
      cases g with
      | mk g =>
        exact congrArg Sigma.SigmaHom.mk (Subtype.ext h)

private theorem barEvaluationObject_ext {d : SimplexCategoryᵒᵖ}
    {a b : MarkedBarEvaluationCategory F x d}
    (h₀ : a.1 = b.1) (h₁ : a.2.label = b.2.label)
    (h₂ : a.2.arrow ≍ b.2.arrow) (h₃ : a.2.value ≍ b.2.value) : a = b := by
  rcases a with ⟨v, a⟩
  rcases b with ⟨w, b⟩
  change v = w at h₀
  subst w
  exact Sigma.ext rfl (heq_of_eq (MarkedBarEvaluationFiber.ext h₁ h₂ h₃))

private theorem barEvaluationFunctor_ext {C : Type v} [Category.{w} C] {e : SimplexCategoryᵒᵖ}
    {L R : C ⥤ MarkedBarEvaluationCategory F x e}
    (h : ∀ a, L.obj a = R.obj a)
    (hl : ∀ a, (L.obj a).2.label = (R.obj a).2.label)
    (hg : ∀ a b (f : a ⟶ b),
    let := homCategoryAtDegree B e
    (barEvaluationLabels F x e).map (L.map f) =
      eqToHom (hl a) ≫ (barEvaluationLabels F x e).map (R.map f) ≫ eqToHom (hl b).symm) :
    L = R := by
  refine CategoryTheory.Functor.ext h (fun a b f ↦ ?_)
  let E := barEvaluationLabels F x e
  apply E.map_injective
  simpa only [CategoryTheory.Functor.map_comp, eqToHom_map] using hg a b f

private theorem markedBarEvaluationDegreeMap_id (d : SimplexCategoryᵒᵖ) :
    markedBarEvaluationDegreeMap F x (𝟙 d) = 𝟭 (MarkedBarEvaluationCategory F x d) := by
  refine barEvaluationFunctor_ext F x ?_ (fun _ ↦ rfl) ?_
  · intro a
    apply barEvaluationObject_ext F x
    · exact (F.diagram.presheaf.value x).map_id_apply d a.1
    · rfl
    · change ((x ⟶[SSet.{u}] a.2.label).map (𝟙 d) a.2.arrow) ≍ a.2.arrow
      exact heq_of_eq ((x ⟶[SSet.{u}] a.2.label).map_id_apply d a.2.arrow)
    · let U := F.diagram.presheaf.value a.2.label
      change (U.map (𝟙 d) a.2.value) ≍ a.2.value
      exact heq_of_eq (U.map_id_apply d a.2.value)
  · intro a b f
    let := homCategoryAtDegree B d
    let T := markedBarEvaluationDegreeMap F x (𝟙 d)
    let L : a.2.label ⟶ b.2.label :=
      (barEvaluationLabels F x d).map (X := T.obj a) (Y := T.obj b) (T.map f)
    let R : a.2.label ⟶ b.2.label := (barEvaluationLabels F x d).map f
    change L = 𝟙 a.2.label ≫ R ≫ 𝟙 b.2.label
    have h : L = R := by
      change Sigma.SigmaHom a b at f
      cases f with
      | @mk v a b g =>
        exact ((a.label ⟶[SSet.{u}] b.label)).map_id_apply d g.val
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem markedBarEvaluationDegreeMap_comp {d e p : SimplexCategoryᵒᵖ}
    (k : d ⟶ e) (l : e ⟶ p) :
    markedBarEvaluationDegreeMap F x (k ≫ l) =
      markedBarEvaluationDegreeMap F x k ⋙ markedBarEvaluationDegreeMap F x l := by
  refine barEvaluationFunctor_ext F x ?_ (fun _ ↦ rfl) ?_
  · intro a
    apply barEvaluationObject_ext F x
    · exact (F.diagram.presheaf.value x).map_comp_apply k l a.1
    · rfl
    · let U := x ⟶[SSet.{u}] a.2.label
      change (U.map (k ≫ l) a.2.arrow) ≍ U.map l (U.map k a.2.arrow)
      exact heq_of_eq (U.map_comp_apply k l a.2.arrow)
    · let U := F.diagram.presheaf.value a.2.label
      change (U.map (k ≫ l) a.2.value) ≍ U.map l (U.map k a.2.value)
      exact heq_of_eq (U.map_comp_apply k l a.2.value)
  · intro a b f
    let := homCategoryAtDegree B p
    let L : a.2.label ⟶ b.2.label :=
      (barEvaluationLabels F x p).map ((markedBarEvaluationDegreeMap F x (k ≫ l)).map f)
    let R : a.2.label ⟶ b.2.label :=
      (barEvaluationLabels F x p).map
        ((markedBarEvaluationDegreeMap F x k ⋙ markedBarEvaluationDegreeMap F x l).map f)
    change L = 𝟙 a.2.label ≫ R ≫ 𝟙 b.2.label
    have h : L = R := by
      change Sigma.SigmaHom a b at f
      cases f with
      | @mk v a b g =>
        exact ((a.label ⟶[SSet.{u}] b.label)).map_comp_apply k l g.val
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The original simplex operators form the vertical simplicial object of
the evaluated factorization categories. -/
def markedBarEvaluationCategorySimplicialObject : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj d := Cat.of (MarkedBarEvaluationCategory F x d)
  map k := (markedBarEvaluationDegreeMap F x k).toCatHom
  map_id d := Cat.Hom.ext (markedBarEvaluationDegreeMap_id F x d)
  map_comp k l := Cat.Hom.ext (markedBarEvaluationDegreeMap_comp F x k l)

/-- The evaluated underlying bar as a bisimplicial set, with the nerves of
the actual horizontal categories of factorizations in each vertical degree. -/
def markedBarEvaluationBisimplicial : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  markedBarEvaluationCategorySimplicialObject F x ⋙ nerveFunctor


/-- The original evaluated simplex is preserved by the vertical
operators on the factorization categories. -/
def markedBarEvaluationCategoryAugmentation :
    markedBarEvaluationCategorySimplicialObject F x ⟶
      F.diagram.presheaf.value x ⋙ typeToCat.{u} where
  app d := (markedBarEvaluationAugmentation F x d).toCatHom
  naturality d e k := by
    apply Cat.Hom.ext
    change markedBarEvaluationDegreeMap F x k ⋙ markedBarEvaluationAugmentation F x e =
      markedBarEvaluationAugmentation F x d ⋙ (typeToCat.map ((F.diagram.presheaf.value x).map k)).toFunctor
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Identity factorizations commute with the original simplex operators. -/
def markedBarEvaluationCategoryIdentity :
    F.diagram.presheaf.value x ⋙ typeToCat.{u} ⟶ markedBarEvaluationCategorySimplicialObject F x where
  app d := (markedBarEvaluationIdentity F x d).toCatHom
  naturality d e k := by
    apply Cat.Hom.ext
    change (typeToCat.map ((F.diagram.presheaf.value x).map k)).toFunctor ⋙
        markedBarEvaluationIdentity F x e =
      markedBarEvaluationIdentity F x d ⋙ markedBarEvaluationDegreeMap F x k
    apply Discrete.functor_ext
    intro v
    exact Sigma.ext rfl (heq_of_eq (MarkedBarEvaluationFiber.restrictDegree_identityFactorization
      F x (v := v) k).symm)

/-- Identity insertion on the underlying bisimplicial evaluations. -/
def markedBarEvaluationBisimplicialIdentity :
    (F.diagram.presheaf.value x ⋙ typeToCat.{u}) ⋙ nerveFunctor ⟶ markedBarEvaluationBisimplicial F x :=
  CategoryTheory.Functor.whiskerRight (markedBarEvaluationCategoryIdentity F x) nerveFunctor

/-- The augmented bisimplicial evaluation sends each factorization to its
original evaluated simplex, viewed as a discrete horizontal nerve. -/
def markedBarEvaluationBisimplicialAugmentation :
    markedBarEvaluationBisimplicial F x ⟶
      (F.diagram.presheaf.value x ⋙ typeToCat.{u}) ⋙ nerveFunctor :=
  CategoryTheory.Functor.whiskerRight (markedBarEvaluationCategoryAugmentation F x) nerveFunctor

/-- Each horizontal nerve comparison in the actual augmented
bisimplicial evaluation is a geometric weak equivalence. -/
theorem geometricWeakEquivalences_markedBarEvaluationBisimplicialAugmentation
    (d : SimplexCategoryᵒᵖ) :
    simplicialGeometricWeakEquivalences ((markedBarEvaluationBisimplicialAugmentation F x).app d) :=
  geometricWeakEquivalences_markedBarEvaluationAugmentation F x d

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
