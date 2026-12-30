module

public import HigherToposTheory.Chapter3.MarkedPresheafBarPointwiseChains
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import Mathlib.CategoryTheory.Sigma.Basic
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)
  (d : SimplexCategoryᵒᵖ)


/-- The degreewise category of all factorizations used by the augmented
bar evaluation. Its components are indexed by actual evaluated simplices. -/
abbrev MarkedBarEvaluationCategory :=
  Σ v : (F.diagram.presheaf.value x).obj d, MarkedBarEvaluationFiber F x d v

/-- Degreewise augmentation on evaluations, keeping the value after the
first arrow and the original contravariant action are composed. -/
def markedBarEvaluationAugmentation : MarkedBarEvaluationCategory F x d ⥤ Discrete ((F.diagram.presheaf.value x).obj d) where
  obj a := Discrete.mk a.1
  map {a b} f := by
    change Sigma.SigmaHom a b at f
    cases f
    exact 𝟙 _
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Choose the identity factorization of the evaluated simplex. -/
def markedBarEvaluationIdentity : Discrete ((F.diagram.presheaf.value x).obj d) ⥤ MarkedBarEvaluationCategory F x d :=
  Discrete.functor fun v ↦ ⟨v, MarkedBarEvaluationFiber.identityFactorization F x d v⟩

/-- Identity insertion is left adjoint to the actual degreewise augmentation.
The counit is the original initial factorization arrow in each fibre. -/
def markedBarEvaluationIdentityAdjunction :
    markedBarEvaluationIdentity F x d ⊣ markedBarEvaluationAugmentation F x d where
  unit := {
    app v := 𝟙 v
    naturality _ _ _ := Subsingleton.elim _ _ }
  counit := {
    app a := Sigma.SigmaHom.mk ((MarkedBarEvaluationFiber.isInitial_identityFactorization
      F x d a.1).to a.2)
    naturality a b f := by
      rcases a with ⟨v, a⟩
      rcases b with ⟨w, b⟩
      change Sigma.SigmaHom (⟨v, a⟩ : MarkedBarEvaluationCategory F x d) ⟨w, b⟩ at f
      cases f with
      | @mk v a b f =>
        let h := MarkedBarEvaluationFiber.isInitial_identityFactorization F x d v
        change Sigma.SigmaHom.mk (𝟙 _ ≫ h.to b) = Sigma.SigmaHom.mk (h.to a ≫ f)
        exact congrArg Sigma.SigmaHom.mk (h.hom_ext _ _) }
  left_triangle_components v := by
    let h := MarkedBarEvaluationFiber.isInitial_identityFactorization F x d v.as
    change Sigma.SigmaHom.mk (𝟙 _ ≫ h.to _) = Sigma.SigmaHom.mk (𝟙 _)
    exact congrArg Sigma.SigmaHom.mk (h.hom_ext _ _)
  right_triangle_components _ := Subsingleton.elim _ _

/-- In every original simplicial degree the nerve of the actual bar
evaluation augmentation is a geometric weak equivalence. -/
theorem geometricWeakEquivalences_markedBarEvaluationAugmentation :
    simplicialGeometricWeakEquivalences (nerveMap (markedBarEvaluationAugmentation F x d)) :=
  simplicialGeometricWeakEquivalences_nerveMap_right_of_adjunction
    (markedBarEvaluationIdentityAdjunction F x d)

variable {d} {e : SimplexCategoryᵒᵖ}

/-- Restrict every degreewise factorization by the original simplex
operator. This acts on the actual vertices and arrows of the bar nerves. -/
def markedBarEvaluationDegreeMap (k : d ⟶ e) :
    MarkedBarEvaluationCategory F x d ⥤ MarkedBarEvaluationCategory F x e :=
  Sigma.desc (fun v ↦ MarkedBarEvaluationFiber.restrictDegree F x (v := v) k ⋙
    Sigma.incl ((F.diagram.presheaf.value x).map k v))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
