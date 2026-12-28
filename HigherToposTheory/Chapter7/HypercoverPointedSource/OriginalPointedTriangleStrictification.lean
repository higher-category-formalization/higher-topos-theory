module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedNativeIntervalEndpoints
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedNativeSliceRelation

/-! Strictify the given pointing triangle while keeping its full native
track and its original projected Kan map. -/

open CategoryTheory Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

private theorem originalNativeTriangle_src {B : KanCat.{u}} (T : spaces.{u} _⦋2⦌)
    (p : onePointSpace.{u} ⟶ B)
    (h : spaces.{u}.δ 1 T = (spacesEdgeOfHom p).edge) :
    T.obj (node 0) = onePointSpace.{u} :=
  congrArg (fun e : spaces.{u} _⦋1⦌ => e.obj (node 0)) h

private theorem originalNativeTriangle_tgt {A B : KanCat.{u}} (T : spaces.{u} _⦋2⦌)
    (f : A ⟶ B) (h : spaces.{u}.δ 0 T = (spacesEdgeOfHom f).edge) :
    T.obj (node 2) = B :=
  congrArg (fun e : spaces.{u} _⦋1⦌ => e.obj (node 1)) h

private theorem pointHom_comp_of_strict {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (g : A ⟶ B) (h : g.hom.app (op ⦋0⦌) a = b) :
    pointHom (Y := A) a ≫ g = pointHom (Y := B) b := by
  apply ObjectProperty.hom_ext
  exact (SSet.const_comp a g.hom).trans (congrArg SSet.const h)

/-- The given pointed triangle admits the literal Kan strictification
whose entire interval projects back to the unchanged pointing track. -/
theorem exists_originalPointedTriangle_strictification {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (f : A ⟶ B) (T : spaces.{u} _⦋2⦌)
    (ht₀ : spaces.{u}.δ 0 T = (spacesEdgeOfHom f).edge)
    (ht₁ : spaces.{u}.δ 1 T = (spacesEdgeOfHom (pointHom (Y := B) b)).edge)
    (ht₂ : spaces.{u}.δ 2 T = (spacesEdgeOfHom (pointHom (Y := A) a)).edge) :
    let q := originalNativeInterval T (originalNativeTriangle_src T _ ht₁) (originalNativeTriangle_tgt T f ht₀)
    ∃ (g : A ⟶ B) (r : (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj B.obj),
      g.hom.app (op ⦋0⦌) a = b ∧
      stdSimplex.δ (1 : Fin 2) ≫ r = functionSpaceDiagramPoint g.hom ∧
      stdSimplex.δ (0 : Fin 2) ≫ r = functionSpaceDiagramPoint f.hom ∧
      r ≫ pointRestriction (B := B) a = q ∧
      ∃ F : (Δ[3] : SSet.{u+1}) ⟶ simplicialNerveFunctor.obj KOp.{u},
        stdSimplex.δ (0 : Fin 4) ≫ F = raisedOppositeTriangle T ∧
        stdSimplex.δ (1 : Fin 4) ≫ F = strictTriangle (liftKanMap g) (liftKanMap (pointHom (Y := A) a)) ∧
        stdSimplex.δ (2 : Fin 4) ≫ F = strictTriangle (𝟙 (originalOppositeKanObj B))
          (liftKanMap (pointHom (Y := B) b)) := by
  intro q
  let h₀ := originalNativeTriangle_src T _ ht₁
  let h₂ := originalNativeTriangle_tgt T f ht₀
  obtain ⟨g, r, hg, h₁, h₀', hr⟩ := exists_strictPointedMap_interval a b f q
    (originalNativeInterval_direct T b h₀ h₂ ht₁) (originalNativeInterval_composite T a f h₀ h₂ ht₂ ht₀)
  exact ⟨g, r, hg, h₁, h₀', hr,
    exists_originalPointedNativeTetrahedron a b f g (pointHom_comp_of_strict a b g hg)
      T ht₀ ht₁ ht₂ h₀ h₂ r h₁ h₀' hr⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
