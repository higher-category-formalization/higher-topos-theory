module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter4.IdempotentCoherence
public import HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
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

The proof composes the strict cubical filler correspondence
`CoherentNerveBoundaryFillers.fillerEquiv` with the interval-cube chart
`simplicialIntervalCubeIso` (`cubeFillEdgeEquiv`, Hub `#3087` item 20, adapted from `Yonoha`'s
readback recipe in
`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3087#issuecomment-7947897345`),
giving the direct readback `catInfinity.twoSimplexEquiv_apply_edge`. The endpoint of the long edge
given by the face `1` is the direct functor `h`, and the one given by the face `0` is the enriched
composite of the other two faces.
-/

public section

open CategoryTheory EnrichedCategory MonoidalClosed Opposite SSet
open HigherToposTheory.CoherentNerveBoundaryFillers
open scoped Simplicial

universe u

namespace HigherToposTheory.catInfinity

noncomputable section

/-- Precomposing a fixed-boundary cubical filler of a coherent-nerve triangle with
`simplicialIntervalCubeIso.hom` identifies `CubeFillers b` directly with edges between the two
prescribed endpoints of the long hom (Hub `#3087` item 20, adapted from `Yonoha`,
`#3087#issuecomment-7947897345`). -/
private def cubeFillEdgeEquiv {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    CubeFillers b ≃ Edge (coherentNerveTriangleEndpoint b 1) (coherentNerveTriangleEndpoint b 0) where
  toFun g := by
    let p := simplicialIntervalCubeIso.hom ≫ g.val
    have h (i : Fin 2) : stdSimplex.δ i ≫ p =
        boundary.ι i ≫ simplicialIntervalCubeBoundaryIso.hom ≫ endpointBoundaryMap b := by
      rw [← boundary.ι_ι, Category.assoc, ← Category.assoc (boundary 1).ι,
        ← simplicialIntervalCubeBoundaryIso_ι, Category.assoc, g.prop]
    refine ⟨SSet.yonedaEquiv p, ?_, ?_⟩
    · change (endpointHom b).δ 1 (SSet.yonedaEquiv p) = coherentNerveTriangleEndpoint b 1
      have hh := congrArg SSet.yonedaEquiv (h 1)
      rw [← Equiv.symm_apply_apply SSet.yonedaEquiv p, stdSimplex.δ_comp_yonedaEquiv_symm,
        Equiv.apply_symm_apply] at hh
      simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
        coherentNerveTriangleEndpoint] using hh
    · change (endpointHom b).δ 0 (SSet.yonedaEquiv p) = coherentNerveTriangleEndpoint b 0
      have hh := congrArg SSet.yonedaEquiv (h 0)
      rw [← Equiv.symm_apply_apply SSet.yonedaEquiv p, stdSimplex.δ_comp_yonedaEquiv_symm,
        Equiv.apply_symm_apply] at hh
      simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
        coherentNerveTriangleEndpoint] using hh
  invFun e := by
    let p := SSet.yonedaEquiv.symm e.edge
    have hp : (boundary 1).ι ≫ p = simplicialIntervalCubeBoundaryIso.hom ≫ endpointBoundaryMap b := by
      apply boundary.hom_ext
      intro i
      rw [boundary.ι_ι_assoc]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
      fin_cases i
      · exact e.tgt_eq
      · exact e.src_eq
    refine ⟨simplicialIntervalCubeIso.inv ≫ p, ?_⟩
    apply (cancel_epi simplicialIntervalCubeBoundaryIso.hom).1
    rw [← Category.assoc, simplicialIntervalCubeBoundaryIso_ι, Category.assoc,
      Iso.hom_inv_id_assoc, hp]
  left_inv g := by
    apply Subtype.ext
    change simplicialIntervalCubeIso.inv ≫
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv (simplicialIntervalCubeIso.hom ≫ g.val)) = g.val
    rw [Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]
  right_inv e := by
    apply Edge.ext
    change SSet.yonedaEquiv
        (simplicialIntervalCubeIso.hom ≫ simplicialIntervalCubeIso.inv ≫
          SSet.yonedaEquiv.symm e.edge) = e.edge
    rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

/-- In any coherent nerve, the fillers of a triangle boundary are the edges between the two
prescribed endpoints of its long hom, obtained directly by composing `fillerEquiv` with
`cubeFillEdgeEquiv`. -/
private def triangleEdgeEquiv {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    NerveFillers b ≃ Edge (coherentNerveTriangleEndpoint b 1) (coherentNerveTriangleEndpoint b 0) :=
  (fillerEquiv b).trans (cubeFillEdgeEquiv b)

private theorem cast_edge_eq {A : SSet.{u}} {a₁ b₁ a₂ b₂ : A _⦋0⦌}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (e : Edge a₁ b₁) :
    (Equiv.cast (show Edge a₁ b₁ = Edge a₂ b₂ by rw [ha, hb]) e).edge = e.edge := by
  subst ha hb
  rfl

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

private theorem triangleEndpoint_one_eq (b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
    {h : (boundaryObj b 0).1 ⟶ (boundaryObj b 2).1}
    (hh : boundary.ι 1 ≫ b = ((edgeEquiv (boundaryObj b 0) (boundaryObj b 2)).symm h).val) :
    coherentNerveTriangleEndpoint b 1 =
      (homVertexEquiv (boundaryObj b 0) (boundaryObj b 2)).symm h := by
  rw [coherentNerveTriangleEndpoint_eq]
  exact trianglePoint_eq b 1 h rfl rfl hh

private theorem triangleEndpoint_zero_eq (b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
    {f : (boundaryObj b 0).1 ⟶ (boundaryObj b 1).1}
    {g : (boundaryObj b 1).1 ⟶ (boundaryObj b 2).1}
    (hf : boundary.ι 2 ≫ b = ((edgeEquiv (boundaryObj b 0) (boundaryObj b 1)).symm f).val)
    (hg : boundary.ι 0 ≫ b = ((edgeEquiv (boundaryObj b 1) (boundaryObj b 2)).symm g).val) :
    coherentNerveTriangleEndpoint b 0 =
      (homVertexEquiv (boundaryObj b 0) (boundaryObj b 2)).symm (f ≫ g) := by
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
  have h₁ := triangleEndpoint_one_eq b hh
  have h₀ := triangleEndpoint_zero_eq b hf hg
  exact (triangleEdgeEquiv b).trans (Equiv.cast (by rw [h₁, h₀]; rfl))

/-- Actual filler readback for `catInfinity.twoSimplexEquiv`: the `1`-simplex underlying the edge
assigned to a `2`-simplex `σ` is read directly off the cubical filler `fillerEquiv b σ` via
`simplicialIntervalCubeIso.hom` (endpoint casts leave the `1`-simplex unchanged; Hub `#3087`
item 20, adapted from `Yonoha`, `#3087#issuecomment-7947897345`). -/
theorem twoSimplexEquiv_apply_edge_heq (b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (hf : boundary.ι 2 ≫ b = ((edgeEquiv C₀ C₁).symm f).val)
    (hg : boundary.ι 0 ≫ b = ((edgeEquiv C₁ C₂).symm g).val)
    (hh : boundary.ι 1 ≫ b = ((edgeEquiv C₀ C₂).symm h).val)
    (σ : {σ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} // (boundary 2).ι ≫ σ = b}) :
    HEq (twoSimplexEquiv b hf hg hh σ).edge
      (SSet.yonedaEquiv (simplicialIntervalCubeIso.hom ≫ (fillerEquiv b σ).val)) := by
  have hx : boundaryObj b 0 = C₀ := boundaryObj_eq b (i := 2) (j := 0) hf
  have hy : boundaryObj b 1 = C₁ := boundaryObj_eq b (i := 2) (j := 1) hf
  have hz : boundaryObj b 2 = C₂ := boundaryObj_eq b (i := 0) (j := 1) hg
  subst hx hy hz
  refine heq_of_eq ?_
  dsimp only [twoSimplexEquiv]
  exact cast_edge_eq (triangleEndpoint_one_eq b hh) (triangleEndpoint_zero_eq b hf hg)
    (triangleEdgeEquiv b σ)

/-- Typed equality form of `twoSimplexEquiv_apply_edge_heq` along the identification of
`endpointHom b` with `C₀ ⟶[SSet.{u + 1}] C₂`. -/
theorem twoSimplexEquiv_apply_edge (b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (hf : boundary.ι 2 ≫ b = ((edgeEquiv C₀ C₁).symm f).val)
    (hg : boundary.ι 0 ≫ b = ((edgeEquiv C₁ C₂).symm g).val)
    (hh : boundary.ι 1 ≫ b = ((edgeEquiv C₀ C₂).symm h).val)
    (σ : {σ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} // (boundary 2).ι ≫ σ = b})
    (hHom : endpointHom b = (C₀ ⟶[SSet.{u + 1}] C₂)) :
    (twoSimplexEquiv b hf hg hh σ).edge =
      (eqToHom hHom).app (op ⦋1⦌)
        (SSet.yonedaEquiv (simplicialIntervalCubeIso.hom ≫ (fillerEquiv b σ).val)) := by
  have hheq := twoSimplexEquiv_apply_edge_heq b hf hg hh σ
  have hcast : ∀ {X Y : SSet.{u + 1}} (e : X = Y) (x : X _⦋1⦌) (y : Y _⦋1⦌),
      HEq y x → y = (eqToHom e).app (op ⦋1⦌) x := by
    rintro X _ rfl x y h
    exact eq_of_heq h
  exact hcast hHom _ _ hheq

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
