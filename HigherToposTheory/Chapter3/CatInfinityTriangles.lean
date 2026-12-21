module

public import HigherToposTheory.Chapter3.CatInfinity
import HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter2.CoherentNerveEdge

/-!
# The 2-simplices of `Cat∞`

[HTT Remark 3.0.0.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=163) (April 9, 2017,
printed p. 145) describes the low-dimensional simplices of `Cat∞`. Its vertices and edges are
treated in `HigherToposTheory.Chapter3.CatInfinity` (`catInfinity.vertexEquiv`,
`catInfinity.edgeEquiv`). This module treats its 2-simplices.

Every boundary of a 2-simplex of `Cat∞` consists of three functors
`f : C₀ ⟶ C₁`, `g : C₁ ⟶ C₂` and `h : C₀ ⟶ C₂`, read off its faces through
`catInfinity.edgeEquiv` (`catInfinity.exists_boundary_functors`). The 2-simplices with that
boundary correspond to the edges of the hom object `Map(C₀, C₂)` from the vertex of `h` to the
vertex of the composite `f ≫ g` (`catInfinity.twoSimplexEquiv`). Hence such a 2-simplex exists
exactly when `Fun(C₀↑, C₂↑)` has an edge from the lift of `h` to the lift of `f ≫ g` that is
invertible in the homotopy category, that is, an invertible natural transformation
(`catInfinity.exists_twoSimplex_iff`).

The proof applies the coherent-nerve triangle machinery of
`HigherToposTheory.Chapter4.IdempotentCoherence` (`coherentNerveTriangleEdge`,
`coherentNerveTriangleEndpoint_eq`, `exists_triangle_of_edge`), which rests on the strict filler
correspondence `CoherentNerveBoundaryFillers.fillerEquiv`. The endpoint of the long edge given
by the face `1` is the direct functor `h`, and the one given by the face `0` is the enriched
composite of the other two faces.
-/

public section

open CategoryTheory EnrichedCategory MonoidalClosed Opposite SSet
open HigherToposTheory.CoherentNerveBoundaryFillers
open scoped Simplicial

universe u

namespace HigherToposTheory.catInfinity

noncomputable section

/-- In any coherent nerve, the fillers of a triangle boundary are the edges between the two
prescribed endpoints of its long hom: `coherentNerveTriangleEdge` is a bijection. -/
private def triangleEdgeEquiv {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    NerveFillers b ≃ Edge (coherentNerveTriangleEndpoint b 1) (coherentNerveTriangleEndpoint b 0) :=
  Equiv.ofBijective (coherentNerveTriangleEdge b) ⟨fun t t' h ↦ by
    apply (fillerEquiv b).injective
    rw [fillerEquiv_apply, fillerEquiv_apply]
    apply Subtype.ext
    have he := congrArg Edge.edge h
    change SSet.yonedaEquiv (simplicialIntervalCubeIso.hom ≫ (endpointFiller b t).val) =
      SSet.yonedaEquiv (simplicialIntervalCubeIso.hom ≫ (endpointFiller b t').val) at he
    exact (cancel_epi _).1 (SSet.yonedaEquiv.injective he),
    fun e ↦ exists_triangle_of_edge b e⟩

private theorem morphismPoint_congr {D : SmallSimplicialCategory.{u}} {x y : D}
    {s t : (simplicialNerveFunctor.obj D) _⦋1⦌} (he : s = t)
    (h₀ : s.obj (node 0) = x) (h₁ : s.obj (node 1) = y)
    (h₀' : t.obj (node 0) = x) (h₁' : t.obj (node 1) = y) :
    coherentNerveMorphismPoint s h₀ h₁ = coherentNerveMorphismPoint t h₀' h₁' := by
  subst he
  rfl

/-- The point of a hom object read off a nerve edge at the endpoint path is the point that
`coherentNerveEdgeEquiv` assigns to it. -/
private theorem morphismPoint_eq_edgeEquiv {D : SmallSimplicialCategory.{u}} {x y : D}
    (e : CoherentNerveEdge x y) (h₀ : (SSet.yonedaEquiv e.val).obj (node 0) = x)
    (h₁ : (SSet.yonedaEquiv e.val).obj (node 1) = y) :
    coherentNerveMorphismPoint (SSet.yonedaEquiv e.val) h₀ h₁ = coherentNerveEdgeEquiv x y e := by
  rw [coherentNerveEdgeEquiv_apply]
  unfold coherentNerveMorphismPoint LeanFormalizations.Quasicategories.RightMappingComparison.homMap
  change _ = ((SSet.yonedaEquiv e.val).map coherentIntervalSource coherentIntervalTarget ≫
    eqToHom _).app (op ⦋0⦌) ((coherentIntervalPathIso.hom).app (op ⦋0⦌) PUnit.unit)
  congr 1
  apply nerveEquiv.injective
  let := intervalPathSubsingleton.{u}
  exact Subsingleton.elim _ _

variable {C₀ C₁ C₂ : SmallQuasicategory.{u}}

private theorem boundaryObj_eq (b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}) {i : Fin 3}
    {j : Fin 2} {C D : SmallQuasicategory.{u}}
    {e : CoherentNerveEdge (show catInfinitySimplicial.{u} from C) D}
    (he : boundary.ι i ≫ b = e.val) :
    boundaryObj b (i.succAbove j) = if j = 0 then C else D := by
  refine (boundaryFaceObjEq b i j).symm.trans ?_
  rw [he]
  fin_cases j
  · exact (coherentNerveEdge_source e.val).symm.trans e.property.1
  · exact (coherentNerveEdge_target e.val).symm.trans e.property.2

private theorem trianglePoint_eq (b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}) (i : Fin 3)
    {C D : SmallQuasicategory.{u}} (k : C.1 ⟶ D.1)
    (hC : boundaryObj b (i.succAbove 0) = C) (hD : boundaryObj b (i.succAbove 1) = D)
    (hk : boundary.ι i ≫ b = ((edgeEquiv C D).symm k).val) :
    (eqToHom (congrArg₂ (fun v w : catInfinitySimplicial.{u} ↦ v ⟶[SSet.{u + 1}] w) hC hD)).app
      (op ⦋0⦌) (triangleBoundaryEdgePoint b i) = (homVertexEquiv C D).symm k := by
  subst hC hD
  change triangleBoundaryEdgePoint b i = _
  let e := (edgeEquiv _ _).symm k
  rw [triangleBoundaryEdgePoint_eq, morphismPoint_congr (congrArg SSet.yonedaEquiv hk) _ _
    ((coherentNerveEdge_source e.val).symm.trans e.property.1)
    ((coherentNerveEdge_target e.val).symm.trans e.property.2), morphismPoint_eq_edgeEquiv]
  exact (Equiv.eq_symm_apply _).2 ((edgeEquiv _ _).apply_symm_apply k)

private def boundaryFace (b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}) (i : Fin 3) :
    CoherentNerveEdge (show catInfinitySimplicial.{u} from boundaryObj b (i.succAbove 0))
      (boundaryObj b (i.succAbove 1)) :=
  ⟨boundary.ι i ≫ b, (coherentNerveEdge_source _).trans (boundaryFaceObjEq b i 0),
    (coherentNerveEdge_target _).trans (boundaryFaceObjEq b i 1)⟩

/-- HTT Remark 3.0.0.4: the faces of a triangle boundary in `Cat∞` are three functors
`f : C₀ ⟶ C₁`, `g : C₁ ⟶ C₂` and `h : C₀ ⟶ C₂`, the faces opposite the vertices `2`, `0` and
`1`. -/
theorem exists_boundary_functors (b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
    ∃ (C₀ C₁ C₂ : SmallQuasicategory.{u}) (f : C₀.1 ⟶ C₁.1) (g : C₁.1 ⟶ C₂.1)
      (h : C₀.1 ⟶ C₂.1),
      boundary.ι 2 ≫ b = ((edgeEquiv C₀ C₁).symm f).val ∧
      boundary.ι 0 ≫ b = ((edgeEquiv C₁ C₂).symm g).val ∧
      boundary.ι 1 ≫ b = ((edgeEquiv C₀ C₂).symm h).val :=
  ⟨boundaryObj b 0, boundaryObj b 1, boundaryObj b 2, edgeEquiv _ _ (boundaryFace b 2),
    edgeEquiv _ _ (boundaryFace b 0), edgeEquiv _ _ (boundaryFace b 1),
    congrArg Subtype.val ((edgeEquiv _ _).symm_apply_apply (boundaryFace b 2)).symm,
    congrArg Subtype.val ((edgeEquiv _ _).symm_apply_apply (boundaryFace b 0)).symm,
    congrArg Subtype.val ((edgeEquiv _ _).symm_apply_apply (boundaryFace b 1)).symm⟩

/-- HTT Remark 3.0.0.4: the 2-simplices of `Cat∞` with boundary `(f, g, h)` are the edges of the
hom object `Map(C₀, C₂)` from the vertex of `h` to the vertex of the composite `f ≫ g`. -/
def twoSimplexEquiv (b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (hf : boundary.ι 2 ≫ b = ((edgeEquiv C₀ C₁).symm f).val)
    (hg : boundary.ι 0 ≫ b = ((edgeEquiv C₁ C₂).symm g).val)
    (hh : boundary.ι 1 ≫ b = ((edgeEquiv C₀ C₂).symm h).val) :
    {σ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} // (boundary 2).ι ≫ σ = b} ≃
      Edge ((homVertexEquiv C₀ C₂).symm h) ((homVertexEquiv C₀ C₂).symm (f ≫ g)) := by
  have hx : boundaryObj b 0 = C₀ := boundaryObj_eq b (i := 2) (j := 0) hf
  have hy : boundaryObj b 1 = C₁ := boundaryObj_eq b (i := 2) (j := 1) hf
  have hz : boundaryObj b 2 = C₂ := boundaryObj_eq b (i := 0) (j := 1) hg
  subst hx hy hz
  have h₁ : coherentNerveTriangleEndpoint b 1 = (homVertexEquiv _ _).symm h := by
    rw [coherentNerveTriangleEndpoint_eq]
    exact trianglePoint_eq b 1 h rfl rfl hh
  have h₀ : coherentNerveTriangleEndpoint b 0 = (homVertexEquiv _ _).symm (f ≫ g) := by
    rw [coherentNerveTriangleEndpoint_eq]
    change enrichedCompositionVertex (triangleBoundaryEdgePoint b 2)
      (triangleBoundaryEdgePoint b 0) = _
    have h2 : triangleBoundaryEdgePoint b 2 =
        (homVertexEquiv (boundaryObj b 0) (boundaryObj b 1)).symm f :=
      trianglePoint_eq b 2 f rfl rfl hf
    have h0 : triangleBoundaryEdgePoint b 0 =
        (homVertexEquiv (boundaryObj b 1) (boundaryObj b 2)).symm g :=
      trianglePoint_eq b 0 g rfl rfl hg
    exact (congrArg₂ enrichedCompositionVertex h2 h0).trans (homVertexEquiv_symm_comp f g)
  exact (triangleEdgeEquiv b).trans (Equiv.cast (by rw [h₁, h₀]; rfl))

/-- HTT Remark 3.0.0.4: a 2-simplex of `Cat∞` with boundary `(f, g, h)` exists exactly when
there is an invertible natural transformation from `h` to `f ≫ g`, an edge of `Fun(C₀↑, C₂↑)`
between their lifts that is invertible in the homotopy category. Non-invertible
transformations do not give 2-simplices. -/
theorem exists_twoSimplex_iff (b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (hf : boundary.ι 2 ≫ b = ((edgeEquiv C₀ C₁).symm f).val)
    (hg : boundary.ι 0 ≫ b = ((edgeEquiv C₁ C₂).symm g).val)
    (hh : boundary.ι 1 ≫ b = ((edgeEquiv C₀ C₂).symm h).val) :
    (∃ σ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}, (boundary 2).ι ≫ σ = b) ↔
      ∃ e : Edge (SSet.unitHomEquiv (funSpace C₀ C₂)
          (curry' ((SSet.uliftFunctor.{u + 1, u}).map h)))
          (SSet.unitHomEquiv (funSpace C₀ C₂)
            (curry' ((SSet.uliftFunctor.{u + 1, u}).map (f ≫ g)))),
        IsIso (HomotopyCategory.homMk e) := by
  let E := twoSimplexEquiv b hf hg hh
  have hv (k : C₀.1 ⟶ C₂.1) : (homInclusion C₀ C₂).app _ ((homVertexEquiv C₀ C₂).symm k) =
      SSet.unitHomEquiv _ (curry' ((SSet.uliftFunctor.{u + 1, u}).map k)) := by
    rw [homInclusion_app_vertex, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨σ, hσ⟩
    let e' := E ⟨σ, hσ⟩
    let e := (e'.map (homInclusion C₀ C₂)).ofEq (hv h) (hv (f ≫ g))
    exact ⟨e, (edge_mem_range_homInclusion_iff C₀ C₂ e).1 ⟨e'.edge, rfl⟩⟩
  · rintro ⟨e, he⟩
    obtain ⟨τ, hτ⟩ := (edge_mem_range_homInclusion_iff C₀ C₂ e).2 he
    have hinj : Function.Injective ((homInclusion C₀ C₂).app (op ⦋0⦌)) :=
      (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
    have hd (i : Fin 2) : (homInclusion C₀ C₂).app _ ((C₀ ⟶[SSet.{u + 1}] C₂).δ i τ) =
        (funSpace C₀ C₂).δ i e.edge := by
      rw [← hτ]
      exact NatTrans.naturality_apply (homInclusion C₀ C₂) _ τ
    let e' : Edge ((homVertexEquiv C₀ C₂).symm h) ((homVertexEquiv C₀ C₂).symm (f ≫ g)) :=
      Edge.mk τ (hinj ((hd 1).trans (e.src_eq.trans (hv h).symm)))
        (hinj ((hd 0).trans (e.tgt_eq.trans (hv (f ≫ g)).symm)))
    exact ⟨(E.symm e').1, (E.symm e').2⟩

end

end HigherToposTheory.catInfinity
