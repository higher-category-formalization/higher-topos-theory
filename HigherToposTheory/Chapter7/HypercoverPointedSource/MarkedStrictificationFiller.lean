module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedStrictificationBoundary
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedStrictificationWhiskerReadback
import all HigherToposTheory.Chapter4.IdempotentCoherence

/-! Fill the strictification boundary using the specified equality of
whiskered long-Hom paths, retaining the four literal face maps. -/

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

private abbrev Ord (D : SmallSimplicialCategory.{u}) := ForgetEnrichment SSet.{u} D

private theorem tetra_vertex_of_edge {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4) (j : Fin 3)
    (k : Fin 2) {x y : Ord D} (r : x ⟶ y)
    (h : stdSimplex.δ j ≫ boundary.ι i ≫ B = strictEdge r) :
    tetraVertex B (i.succAbove (j.succAbove k)) = (![x, y] : Fin 2 → Ord D) k := by
  have he := (congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _)
  have hv := congrArg (fun f => f.obj (node k))
    (SSet.yonedaEquiv_naturality (SimplexCategory.δ j) (boundary.ι i ≫ B))
  have hs : ((simplicialNerveEdge r).edge).obj (node k) = (![x, y] : Fin 2 → Ord D) k := by
    fin_cases k <;> rfl
  exact (tetraFaceObjEq B i (j.succAbove k)).symm.trans
    (hv.trans ((congrArg (fun f => f.obj (node k)) he).trans hs))

private theorem tetra_path_of_face {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4)
    (T : (Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (hT : boundary.ι i ≫ B = T) {x y : D}
    (hx : tetraVertex B (i.succAbove 0) = x) (hy : tetraVertex B (i.succAbove 2) = y)
    (k : ((SSet.yonedaEquiv T).obj (node 0) ⟶[SSet.{u}] (SSet.yonedaEquiv T).obj (node 2)) =
      (x ⟶[SSet.{u}] y))
    (ell : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    (h : coherentNerveTrianglePath T ≫ eqToHom k = ell) :
    tetraTrianglePath B i ≫ eqToHom (congrArg₂ (fun v w : D => v ⟶[SSet.{u}] w) hx hy) = ell := by
  subst T
  unfold tetraTrianglePath tetraFaceMap coherentNerveTrianglePath at *
  rw [Category.assoc, Category.assoc, eqToHom_trans, ← Category.assoc]
  exact h

/-- The specified lifted path and original long-Hom path agree after
whiskering. Their four given strictification faces therefore bound an
actual coherent tetrahedron. -/
theorem exists_markedStrictificationTetrahedron {D : SmallSimplicialCategory.{u}} {w d j a : Ord D}
    (r : w ⟶ d) (g : d ⟶ j) (m : j ⟶ a) (p : d ⟶ a) (q : w ⟶ j)
    (hw : (w ⟶[SSet.{u}] a).KanComplex) (hcomm : q ≫ m = r ≫ p)
    (T E : (Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (T₂ : stdSimplex.δ (2 : Fin 3) ≫ T = strictEdge g)
    (T₁ : stdSimplex.δ (1 : Fin 3) ≫ T = strictEdge p)
    (T₀ : stdSimplex.δ (0 : Fin 3) ≫ T = strictEdge m)
    (E₂ : stdSimplex.δ (2 : Fin 3) ≫ E = strictEdge r)
    (E₁ : stdSimplex.δ (1 : Fin 3) ≫ E = strictEdge q)
    (E₀ : stdSimplex.δ (0 : Fin 3) ≫ E = strictEdge g)
    (γ : (Δ[1] : SSet.{u}) ⟶ (d ⟶[SSet.{u}] a))
    (ell : (Δ[1] : SSet.{u}) ⟶ (w ⟶[SSet.{u}] j))
    (kT : ((SSet.yonedaEquiv T).obj (node 0) ⟶[SSet.{u}] (SSet.yonedaEquiv T).obj (node 2)) =
      (d ⟶[SSet.{u}] a))
    (kE : ((SSet.yonedaEquiv E).obj (node 0) ⟶[SSet.{u}] (SSet.yonedaEquiv E).obj (node 2)) =
      (w ⟶[SSet.{u}] j))
    (hT : coherentNerveTrianglePath T ≫ eqToHom kT = γ)
    (hE : coherentNerveTrianglePath E ≫ eqToHom kE = ell)
    (hLift : ell ≫ eHomWhiskerLeft SSet.{u} w m = γ ≫ eHomWhiskerRight SSet.{u} r a) :
    ∃ F : (Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D,
      stdSimplex.δ (0 : Fin 4) ≫ F = T ∧
      stdSimplex.δ (1 : Fin 4) ≫ F = strictTriangle q m ∧
      stdSimplex.δ (2 : Fin 4) ≫ F = strictTriangle r p ∧
      stdSimplex.δ (3 : Fin 4) ≫ F = E := by
  obtain ⟨B, h₀, h₁, h₂, h₃⟩ := exists_markedStrictificationBoundary
    r g m p q hcomm T E T₂ T₁ T₀ E₂ E₁ E₀
  have hr : stdSimplex.δ (2 : Fin 3) ≫ boundary.ι (3 : Fin 4) ≫ B = strictEdge r :=
    (congrArg (stdSimplex.δ (2 : Fin 3) ≫ ·) h₃).trans E₂
  have hg : stdSimplex.δ (0 : Fin 3) ≫ boundary.ι (3 : Fin 4) ≫ B = strictEdge g :=
    (congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) h₃).trans E₀
  have hm : stdSimplex.δ (0 : Fin 3) ≫ boundary.ι (0 : Fin 4) ≫ B = strictEdge m :=
    (congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) h₀).trans T₀
  let V : Fin 4 → Ord D := ![w, d, j, a]
  have hV (i : Fin 4) : tetraVertex B i = V i := by
    fin_cases i
    · exact tetra_vertex_of_edge B 3 2 0 r hr
    · exact tetra_vertex_of_edge B 3 2 1 r hr
    · exact tetra_vertex_of_edge B 3 0 1 g hg
    · exact tetra_vertex_of_edge B 0 0 1 m hm
  let hEnd : endpointHom B = (w ⟶[SSet.{u}] a) :=
    congrArg₂ (fun x y : D => x ⟶[SSet.{u}] y) (hV 0) (hV 3)
  let : (endpointHom B).KanComplex := hEnd.symm ▸ hw
  have hγ := tetra_path_of_face B 0 T h₀ (hV 1) (hV 3) kT γ hT
  have hell := tetra_path_of_face B 3 E h₃ (hV 0) (hV 2) kE ell hE
  obtain ⟨F⟩ := exists_tetrahedron_of_strictification_paths B V hV r m hr hm
    (ComposableArrows.mk₂ q m) (ComposableArrows.mk₂ r p) h₁ h₂ γ ell hγ hell hLift
  have face (i : Fin 4) : stdSimplex.δ i ≫ F.val = boundary.ι i ≫ B := by
    rw [← boundary.ι_ι_assoc, F.property]
  exact ⟨F.val, (face 0).trans h₀, (face 1).trans h₁, (face 2).trans h₂, (face 3).trans h₃⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
