module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedSliceSimplexReadback
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory

/-! Assemble the two prescribed triangles and the two strict composites
into one boundary with exactly the four required faces. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

private abbrev Und (D : SmallSimplicialCategory.{u}) := ForgetEnrichment SSet.{u} D

private abbrev strictEdge {D : SmallSimplicialCategory.{u}} {x y : Und D} (f : x ⟶ y) :=
  SSet.yonedaEquiv.symm (simplicialNerveEdge f).edge

private abbrev strictTriangle {D : SmallSimplicialCategory.{u}} {x y z : Und D} (f : x ⟶ y) (g : y ⟶ z) : (Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D :=
  SSet.yonedaEquiv.symm (ordinaryChainSimplex (ComposableArrows.mk₂ f g))

private theorem strictTriangle_faces {D : SmallSimplicialCategory.{u}} {x y z : Und D}
    (f : x ⟶ y) (g : y ⟶ z) :
    stdSimplex.δ (2 : Fin 3) ≫ strictTriangle f g = strictEdge f ∧
    stdSimplex.δ (1 : Fin 3) ≫ strictTriangle f g = strictEdge (f ≫ g) ∧
    stdSimplex.δ (0 : Fin 3) ≫ strictTriangle f g = strictEdge g := by
  let F := ordinaryToSimplicialNerve (Und D)
  have ht : strictTriangle f g = NerveSimplices.triangle f g ≫ F :=
    (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₂ f g) F).symm
  have he {a b : Und D} (p : a ⟶ b) : NerveSimplices.edge p ≫ F = strictEdge p :=
    SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₁ p) F
  have h (i : Fin 3) :
      stdSimplex.δ i ≫ strictTriangle f g =
        (stdSimplex.δ i ≫ NerveSimplices.triangle f g) ≫ F :=
    (congrArg (stdSimplex.δ i ≫ ·) ht).trans (Category.assoc _ _ _).symm
  exact ⟨(h 2).trans ((congrArg (· ≫ F) (NerveSimplices.triangle_face01 f g)).trans (he f)),
    (h 1).trans ((congrArg (· ≫ F) (NerveSimplices.triangle_face02 f g)).trans (he (f ≫ g))),
    (h 0).trans ((congrArg (· ≫ F) (NerveSimplices.triangle_face12 f g)).trans (he g))⟩

/-- The two specified faces glue with the two strict triangles whenever
the corrected arrow has the stipulated strict mark equation. -/
theorem exists_markedStrictificationBoundary {D : SmallSimplicialCategory.{u}} {w d j a : Und D}
    (r : w ⟶ d) (g : d ⟶ j) (m : j ⟶ a) (p : d ⟶ a) (q : w ⟶ j)
    (hcomm : q ≫ m = r ≫ p)
    (T E : (Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (T₂ : stdSimplex.δ (2 : Fin 3) ≫ T = strictEdge g)
    (T₁ : stdSimplex.δ (1 : Fin 3) ≫ T = strictEdge p)
    (T₀ : stdSimplex.δ (0 : Fin 3) ≫ T = strictEdge m)
    (E₂ : stdSimplex.δ (2 : Fin 3) ≫ E = strictEdge r)
    (E₁ : stdSimplex.δ (1 : Fin 3) ≫ E = strictEdge q)
    (E₀ : stdSimplex.δ (0 : Fin 3) ≫ E = strictEdge g) :
    ∃ B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D,
      boundary.ι (0 : Fin 4) ≫ B = T ∧
      boundary.ι (1 : Fin 4) ≫ B = strictTriangle q m ∧
      boundary.ι (2 : Fin 4) ≫ B = strictTriangle r p ∧
      boundary.ι (3 : Fin 4) ≫ B = E := by
  let F : Fin 4 → ((Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :=
    ![T, strictTriangle q m, strictTriangle r p, E]
  obtain ⟨Q₂, Q₁, Q₀⟩ := strictTriangle_faces q m
  obtain ⟨R₂, R₁, R₀⟩ := strictTriangle_faces r p
  have compat (i k : Fin 4) (hik : i < k) :
      stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hik)) ≫ F i =
        stdSimplex.δ (i.castPred (Fin.ne_last_of_lt hik)) ≫ F k := by
    fin_cases i <;> fin_cases k <;> simp only [Fin.lt_def] at hik <;> try omega
    · exact T₀.trans Q₀.symm
    · exact T₁.trans R₀.symm
    · exact T₂.trans E₀.symm
    · exact Q₁.trans ((congrArg (fun x => strictEdge x) hcomm).trans R₁.symm)
    · exact Q₂.trans E₁.symm
    · exact R₂.trans E₂.symm
  obtain ⟨B, h⟩ := exists_marked_tetrahedron_boundary F compat
  exact ⟨B, h 0, h 1, h 2, h 3⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
