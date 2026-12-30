module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep4a

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory Limits
  HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification
open HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 7d-3: `SqPoset` 3-simplex comparison (`hd₀ ≫ h_w0(1) = ha₂ ≫ θ_P(U')`) -/

section SqPosetComparison

/-- Any 2-simplex factoring through `ordinaryToSimplicialNerve` has degenerate 2-cell in the
enriched Hom complex. -/
private theorem ordinaryToSimplicialNerve_twoSimplexHomEdge_id
    {C : SmallSimplicialCategory.{u + 2}}
    (τ_ord : (Δ[2] : SSet.{u + 2}) ⟶ nerve (ForgetEnrichment SSet.{u + 2} C)) :
    let τ := τ_ord ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} C)
    ((SSet.yonedaEquiv τ).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌)
        thickTriangleEdge.{u + 2}.edge =
      (Edge.id (((SSet.yonedaEquiv τ).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
  intro τ
  let c : ComposableArrows (ForgetEnrichment SSet.{u + 2} C) 2 := SSet.yonedaEquiv τ_ord
  have hY : SSet.yonedaEquiv τ = ordinaryChainSimplex c := by
    change ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} C)).app (op ⦋2⦌) c) =
      ordinaryChainSimplex c
    rfl
  rw [hY, ordinaryChainSimplex_map c (thickObj 2 0) (thickObj 2 2) (by decide)]
  let g := eHomEquiv SSet.{u + 2} (c.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)))
  change g.app (op ⦋1⦌) PUnit.unit =
    (Edge.id (g.app (op ⦋0⦌) PUnit.unit)).edge
  rw [Edge.id_edge]
  exact ConcreteCategory.congr_hom (g.naturality (SimplexCategory.σ (0 : Fin 1)).op) PUnit.unit

/-- Opposite of a 2-simplex factoring through `ordinaryToSimplicialNerve` has degenerate 2-cell. -/
private theorem opTwoSimplex_ordinary_twoSimplexHomEdge_id
    {A B : SmallQuasicategory.{u + 1}}
    (τ_ord : (Δ[2] : SSet.{u + 2}) ⟶
      nerve (ForgetEnrichment SSet.{u + 2} ambientOppositeQuasicategories.{u + 1}))
    (h0 : ((SSet.yonedaEquiv τ_ord).obj 0) = ForgetEnrichment.of SSet.{u + 2} (op B))
    (h2 : ((SSet.yonedaEquiv τ_ord).obj 2) = ForgetEnrichment.of SSet.{u + 2} (op A)) :
    let τ_amb := τ_ord ≫ ordinaryToSimplicialNerve
      (ForgetEnrichment SSet.{u + 2} ambientOppositeQuasicategories.{u + 1})
    ∃ v, (twoSimplexHomEdge (opTwoSimplex τ_amb)).edge = (Edge.id v).edge := by
  intro τ_amb
  refine opTwoSimplex_twoSimplexHomEdge_id_of_amb (A := A) (B := B) τ_amb ?_ ?_
    (ordinaryToSimplicialNerve_twoSimplexHomEdge_id τ_ord)
  · change (ordinaryChainSimplex (SSet.yonedaEquiv τ_ord)).obj (thickObj 2 0) = op B
    rw [ordinaryChainSimplex_obj]; exact h0
  · change (ordinaryChainSimplex (SSet.yonedaEquiv τ_ord)).obj (thickObj 2 2) = op A
    rw [ordinaryChainSimplex_obj]; exact h2

/-- Helper: given `e : Δ[1] ⟶ largeCatInfinity` equal to `catInfinityEdgeOf f` for `f : A ⟶ B`,
its `thickVert (thickPath 0 1)` hom-vertex corresponds under `catInfinity.homVertexEquiv` to `f`. -/
private theorem homVertexEquiv_of_eq_catInfinityEdgeOf
    {A B : SmallQuasicategory.{u + 1}} (f : A.1 ⟶ B.1)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) (he : e = catInfinityEdgeOf f)
    (h0 : (SSet.yonedaEquiv e).obj (thickObj 1 0) = A)
    (h1 : (SSet.yonedaEquiv e).obj (thickObj 1 1) = B) :
    catInfinity.homVertexEquiv A B
      ((eqToHom (by rw [h0, h1]) :
        ((SSet.yonedaEquiv e).obj (thickObj 1 0) ⟶[SSet.{u + 2}]
          (SSet.yonedaEquiv e).obj (thickObj 1 1)) ⟶ (A ⟶[SSet.{u + 2}] B)).app (op ⦋0⦌)
        (((SSet.yonedaEquiv e).map (thickObj 1 0) (thickObj 1 1)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide))))) = f := by
  subst he
  have hEdge : coherentNerveEdgeEquiv (C := catInfinitySimplicial.{u + 1}) A B
      ((catInfinity.edgeEquiv A B).symm f) = (catInfinity.homVertexEquiv A B).symm f := by
    have h := (catInfinity.edgeEquiv A B).apply_symm_apply f
    dsimp only [catInfinity.edgeEquiv, Equiv.trans_apply] at h
    exact (catInfinity.homVertexEquiv A B).injective (h.trans (Equiv.apply_symm_apply _ f).symm)
  apply (catInfinity.homVertexEquiv A B).symm.injective
  rw [Equiv.symm_apply_apply, ← hEdge, coherentNerveEdgeEquiv_apply]
  have hS : (SSet.yonedaEquiv (catInfinityEdgeOf f)).obj coherentIntervalSource = A := h0
  have hT : (SSet.yonedaEquiv (catInfinityEdgeOf f)).obj coherentIntervalTarget = B := h1
  change (eqToHom (by rw [h0, h1]) :
    ((SSet.yonedaEquiv (catInfinityEdgeOf f)).obj (thickObj 1 0) ⟶[SSet.{u + 2}]
      (SSet.yonedaEquiv (catInfinityEdgeOf f)).obj (thickObj 1 1)) ⟶ (A ⟶[SSet.{u + 2}] B)).app (op ⦋0⦌)
      (((SSet.yonedaEquiv (catInfinityEdgeOf f)).map (thickObj 1 0) (thickObj 1 1)).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide)))) =
    (eqToHom (by rw [hS, hT]) :
      ((SSet.yonedaEquiv (catInfinityEdgeOf f)).obj coherentIntervalSource ⟶[SSet.{u + 2}]
        (SSet.yonedaEquiv (catInfinityEdgeOf f)).obj coherentIntervalTarget) ⟶ (A ⟶[SSet.{u + 2}] B)).app (op ⦋0⦌)
      (((SSet.yonedaEquiv (catInfinityEdgeOf f)).map coherentIntervalSource coherentIntervalTarget).app (op ⦋0⦌)
        (coherentIntervalPathIso.hom.app (op ⦋0⦌) PUnit.unit))
  refine congrArg ((eqToHom (by rw [h0, h1]) :
      ((SSet.yonedaEquiv (catInfinityEdgeOf f)).obj (thickObj 1 0) ⟶[SSet.{u + 2}]
        (SSet.yonedaEquiv (catInfinityEdgeOf f)).obj (thickObj 1 1)) ⟶ (A ⟶[SSet.{u + 2}] B)).app (op ⦋0⦌))
    (congrArg (((SSet.yonedaEquiv (catInfinityEdgeOf f)).map (thickObj 1 0) (thickObj 1 1)).app (op ⦋0⦌)) ?_)
  apply ComposableArrows.ext₀
  apply SimplicialThickening.Path.ext
  ext x
  rcases x with ⟨x⟩; fin_cases x
  · exact iff_of_true (by simp [thickPath, thickeningEndpointPath])
      ((coherentIntervalPathIso.hom.app (op ⦋0⦌) PUnit.unit).obj 0).left
  · exact iff_of_true (by simp [thickPath, thickeningEndpointPath])
      ((coherentIntervalPathIso.hom.app (op ⦋0⦌) PUnit.unit).obj 0).right

/-- Monotone map `⦋1⦌ ⟶ ⦋n⦌` selecting endpoints `i ≤ j`. -/
private def simplexEdge {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun k : Fin 2 ↦ if k = 0 then i else j, fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact hij
    · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hab)
    · exact le_rfl⟩

/-- Extracting the functor `f_{i,j} : C_i ⟶ C_j` on an edge `(i, j)` of `σ : Δ[n] ⟶ largeCatInfinity`
from an identification of the restricted 1-simplex `stdSimplex.map (simplexEdge i j hij) ≫ σ = catInfinityEdgeOf f`. -/
private theorem simplex_edge_homVertexEquiv_of_catInfinityEdgeOf
    {n : ℕ} {A B : SmallQuasicategory.{u + 1}} (f : A.1 ⟶ B.1)
    (σ : (Δ[n] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (i j : Fin (n + 1)) (hij : i ≤ j)
    (h0 : (SSet.yonedaEquiv σ).obj (thickObj n i) = A)
    (h1 : (SSet.yonedaEquiv σ).obj (thickObj n j) = B)
    (hEdge : stdSimplex.map (simplexEdge i j hij) ≫ σ = catInfinityEdgeOf f) :
    catInfinity.homVertexEquiv A B
      ((eqToHom (by rw [h0, h1]) :
        ((SSet.yonedaEquiv σ).obj (thickObj n i) ⟶[SSet.{u + 2}]
          (SSet.yonedaEquiv σ).obj (thickObj n j)) ⟶ (A ⟶[SSet.{u + 2}] B)).app (op ⦋0⦌)
        (((SSet.yonedaEquiv σ).map (thickObj n i) (thickObj n j)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := n) i j hij)))) = f := by
  let α : ⦋1⦌ ⟶ ⦋n⦌ := simplexEdge i j hij
  have hY : SSet.yonedaEquiv (stdSimplex.map α ≫ σ) =
      cosimplicialThickening.map α ≫ SSet.yonedaEquiv σ :=
    yonedaEquiv_stdSimplex_map_comp_nerve α σ
  have h0' : (SSet.yonedaEquiv (stdSimplex.map α ≫ σ)).obj (thickObj 1 0) = A := by
    rw [hY]; exact h0
  have h1' : (SSet.yonedaEquiv (stdSimplex.map α ≫ σ)).obj (thickObj 1 1) = B := by
    rw [hY]; exact h1
  rw [← homVertexEquiv_of_eq_catInfinityEdgeOf f (stdSimplex.map α ≫ σ) hEdge h0' h1']
  congr 1
  have hCong : ∀ {G₁ G₂ : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ catInfinitySimplicial.{u + 1}}
      (hG : G₁ = G₂) (ha1 : G₁.obj (thickObj 1 0) = A) (hb1 : G₁.obj (thickObj 1 1) = B),
      (eqToHom (by rw [ha1, hb1]) : (G₁.obj (thickObj 1 0) ⟶[SSet.{u + 2}] G₁.obj (thickObj 1 1)) ⟶
          (A ⟶[SSet.{u + 2}] B)).app (op ⦋0⦌)
        ((G₁.map (thickObj 1 0) (thickObj 1 1)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide)))) =
      (eqToHom (by rw [← hG, ha1, hb1]) : (G₂.obj (thickObj 1 0) ⟶[SSet.{u + 2}] G₂.obj (thickObj 1 1)) ⟶
          (A ⟶[SSet.{u + 2}] B)).app (op ⦋0⦌)
        ((G₂.map (thickObj 1 0) (thickObj 1 1)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide)))) := by
    rintro _ _ rfl _ _; rfl
  rw [hCong hY h0' h1']
  change (eqToHom (by rw [h0, h1]) :
      ((SSet.yonedaEquiv σ).obj (thickObj n i) ⟶[SSet.{u + 2}]
        (SSet.yonedaEquiv σ).obj (thickObj n j)) ⟶ (A ⟶[SSet.{u + 2}] B)).app (op ⦋0⦌) _ =
    (eqToHom (by rw [h0, h1]) :
      ((SSet.yonedaEquiv σ).obj (thickObj n i) ⟶[SSet.{u + 2}]
        (SSet.yonedaEquiv σ).obj (thickObj n j)) ⟶ (A ⟶[SSet.{u + 2}] B)).app (op ⦋0⦌)
      (((SSet.yonedaEquiv σ).map (thickObj n i) (thickObj n j)).app (op ⦋0⦌)
        (((cosimplicialThickening.{u + 2}.map α).map (thickObj 1 0) (thickObj 1 1)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide)))))
  congr 2
  apply ComposableArrows.ext₀
  apply SimplicialThickening.Path.ext
  ext x
  simp only [thickVert, thickPath]
  change (x = ULift.up i ∨ x = ULift.up j) ↔ _
  constructor
  · rintro (rfl | rfl)
    · exact ⟨ULift.up 0, Or.inl rfl, rfl⟩
    · exact ⟨ULift.up 1, Or.inr rfl, rfl⟩
  · rintro ⟨⟨k⟩, (hk | hk), rfl⟩
    · have hk0 : k = 0 := congrArg ULift.down hk; subst hk0; exact Or.inl rfl
    · have hk1 : k = 1 := congrArg ULift.down hk; subst hk1; exact Or.inr rfl

/-- Opposite of `opEdge` for a 1-simplex `e_amb : Δ[1] ⟶ ambientOppositeCatInfinity`. -/
private abbrev opOneSimplex (e_amb : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
  (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
    SSet.opFunctor.map (e_amb ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
    (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom

private theorem opThreeSimplex_edge (σ_amb : (Δ[3] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (i j : Fin 4) (hij : i ≤ j) :
    stdSimplex.map (simplexEdge i j hij) ≫ opThreeSimplex σ_amb =
      opOneSimplex (stdSimplex.map (simplexEdge j.rev i.rev (Fin.rev_le_rev.2 hij)) ≫ σ_amb) := by
  have hOp3 : opThreeSimplex σ_amb =
      (stdSimplex.opIso.{u + 2} ⦋3⦌).inv ≫
        SSet.opFunctor.map (σ_amb ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom := by
    apply SSet.yonedaEquiv.injective
    dsimp only [opThreeSimplex]
    rw [Equiv.apply_symm_apply]
    have hId : (SSet.yonedaEquiv ((stdSimplex.opIso.{u + 2} ⦋3⦌).inv ≫
        SSet.opFunctor.map (σ_amb ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom)) =
      opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv).app (op ⦋3⦌) (SSet.yonedaEquiv σ_amb)) := by
      have h1 : ∀ {X : SSet.{u + 2}} (x : X.op _⦋3⦌),
          SSet.yonedaEquiv ((stdSimplex.opIso.{u + 2} ⦋3⦌).inv ≫
            SSet.opFunctor.map (SSet.yonedaEquiv.symm x) ≫
            (SSet.opFunctorCompOpFunctorIso.app X).hom) = opObjEquiv x := by
        intro X x
        apply opObjEquiv.symm.injective
        refine Eq.trans ?_ (opObjEquiv.symm_apply_apply x).symm
        change (SSet.opFunctor.map (SSet.yonedaEquiv.symm x)).app (op ⦋3⦌)
          (((stdSimplex.opIso.{u + 2} ⦋3⦌).inv).app (op ⦋3⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋3⦌))) = x
        have hStd : ((stdSimplex.opIso.{u + 2} ⦋3⦌).inv).app (op ⦋3⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋3⦌)) =
            opObjEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋3⦌)) := by
          apply opObjEquiv.injective; rw [Equiv.apply_symm_apply]
          apply stdSimplex.ext; intro k; fin_cases k <;> rfl
        rw [hStd]
        exact Equiv.apply_symm_apply SSet.yonedaEquiv x
      have h2 := h1 (SSet.yonedaEquiv (σ_amb ≫ catInfinity.oppositeIso.{u + 1}.inv))
      rw [Equiv.symm_apply_apply SSet.yonedaEquiv, SSet.yonedaEquiv_comp] at h2
      exact h2
    exact hId.symm
  rw [hOp3]
  dsimp only [opOneSimplex]
  have hOp : stdSimplex.map (simplexEdge i j hij) ≫ (stdSimplex.opIso.{u + 2} ⦋3⦌).inv =
      (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
        SSet.opFunctor.map (stdSimplex.map (simplexEdge j.rev i.rev (Fin.rev_le_rev.2 hij))) := by
    apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective; apply stdSimplex.ext; intro k
    fin_cases k <;> rfl
  rw [← Category.assoc, hOp, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
    ← SSet.opFunctor.map_comp, Category.assoc]

private theorem opOneSimplex_const (C : SmallQuasicategory.{u + 1}) :
    opOneSimplex (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C))) =
      catInfinityEdgeOf (𝟙 C.1) := by
  dsimp only [catInfinityEdgeOf]
  rw [catInfinity_edgeEquiv_symm_id_eq_const (catInfinity.vertexEquiv.symm C) C
    (Equiv.apply_symm_apply _ _)]
  have hConst : (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C)) :
        (Δ[1] : SSet.{u + 2}) ⟶ _) ≫ catInfinity.oppositeIso.{u + 1}.inv =
      SSet.const (opObjEquiv.symm (catInfinity.vertexEquiv.symm C)) := by
    rw [Iso.comp_inv_eq, SSet.const_comp]
    congr 1
    apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
    rw [Equiv.apply_symm_apply, catInfinity.oppositeIso_vertex, Equiv.apply_symm_apply]
  dsimp only [opOneSimplex]; rw [hConst]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl

set_option maxHeartbeats 1200000 in
/-- **3-simplex evaluation with degenerate `δ 3` and identity `2→3` edge:**
Given `σ : Δ[3] ⟶ largeCatInfinity` with vertices `(qcPoint, C₁, C₃, C₃)`, `f₀₁ : Δ[0] ⟶ C₁`,
`f₁₂ : C₁ ⟶ C₃`, `f₁₃ : C₁ ⟶ C₃`, `f₂₃ = 𝟙 C₃`, and degenerate `δ 3 ≫ σ`, produces a natural
isomorphism `θ : Ho(L.map f₁₃) ≅ Ho(L.map f₁₂)` and edges `e₂` (from `δ 2 ≫ σ`), `e₁` (from
`δ 1 ≫ σ`) in `catInfinity.lift C₃` with `homMk e₂ ≫ θ.hom.app (mk (ULift.up (f₀₁ 0))) = homMk e₁`! -/
private theorem threeSimplex_evalPoint_natIso_of_id_δ3
    {C₁ C₃ : SmallQuasicategory.{u + 1}}
    (σ : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (h0 : (SSet.yonedaEquiv σ).obj (thickObj 3 0) = qcPoint.{u})
    (h1 : (SSet.yonedaEquiv σ).obj (thickObj 3 1) = C₁)
    (h2 : (SSet.yonedaEquiv σ).obj (thickObj 3 2) = C₃)
    (h3 : (SSet.yonedaEquiv σ).obj (thickObj 3 3) = C₃)
    (f01 : qcPoint.{u}.1 ⟶ C₁.1) (f12 f13 : C₁.1 ⟶ C₃.1)
    (hf01 : stdSimplex.map (simplexEdge (0 : Fin 4) 1 (by decide)) ≫ σ = catInfinityEdgeOf f01)
    (hf12 : stdSimplex.map (simplexEdge (1 : Fin 4) 2 (by decide)) ≫ σ = catInfinityEdgeOf f12)
    (hf13 : stdSimplex.map (simplexEdge (1 : Fin 4) 3 (by decide)) ≫ σ = catInfinityEdgeOf f13)
    (hf23 : stdSimplex.map (simplexEdge (2 : Fin 4) 3 (by decide)) ≫ σ = catInfinityEdgeOf (𝟙 C₃.1))
    (hδ3 : ∃ v, (twoSimplexHomEdge (stdSimplex.δ (3 : Fin 4) ≫ σ)).edge = (Edge.id v).edge) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let x1 : (catInfinity.lift C₁) _⦋0⦌ := ULift.up (f01.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    have hFace (k : Fin 4) :
        SSet.yonedaEquiv (stdSimplex.δ k ≫ σ) =
          cosimplicialThickening.map (SimplexCategory.δ k) ≫ SSet.yonedaEquiv σ :=
      yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.δ k) σ
    ∃ (θ : mapHomotopyCategory (L.map f13) ≅ mapHomotopyCategory (L.map f12))
      (u : (catInfinity.lift C₃) _⦋0⦌)
      (e₂ : Edge u ((L.map f13).app (op ⦋0⦌) x1))
      (e₁ : Edge u ((L.map f12).app (op ⦋0⦌) x1)),
      e₂.edge = (evalPointHom C₃).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (stdSimplex.δ (2 : Fin 4) ≫ σ)
          (by rw [hFace 2]; exact h0) (by rw [hFace 2]; exact h3)) ∧
      e₁.edge = (evalPointHom C₃).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (stdSimplex.δ (1 : Fin 4) ≫ σ)
          (by rw [hFace 1]; exact h0) (by rw [hFace 1]; exact h3)) ∧
      homMk e₂ ≫ θ.hom.app (HomotopyCategory.mk x1) = homMk e₁ := by
  intro L x1 hFace
  have := C₃.2
  have : (catInfinity.lift C₃).Quasicategory := (quasicategory_ulift_iff C₃.1).2 inferInstance
  -- Step 1: Build `θ` from `exists_natIso_of_twoSimplexHomEdge (δ 0 ≫ σ)`!
  let τ₀ := stdSimplex.δ (0 : Fin 4) ≫ σ
  obtain ⟨θ₀, hθ₀⟩ := exists_natIso_of_twoSimplexHomEdge τ₀
  have h1' : (SSet.yonedaEquiv τ₀).obj (thickObj 2 0) = C₁ := by rw [hFace 0]; exact h1
  have h2' : (SSet.yonedaEquiv τ₀).obj (thickObj 2 1) = C₃ := by rw [hFace 0]; exact h2
  have h3' : (SSet.yonedaEquiv τ₀).obj (thickObj 2 2) = C₃ := by rw [hFace 0]; exact h3
  have hf12_τ : stdSimplex.map (simplexEdge (0 : Fin 3) 1 (by decide)) ≫ τ₀ = catInfinityEdgeOf f12 := by
    dsimp only [τ₀]; rw [stdSimplex_δ_eq_map, ← Category.assoc, ← stdSimplex.map_comp]
    refine Eq.trans ?_ hf12; congr 1
    exact congrArg stdSimplex.map (by ext k; fin_cases k <;> rfl)
  have hf13_τ : stdSimplex.map (simplexEdge (0 : Fin 3) 2 (by decide)) ≫ τ₀ = catInfinityEdgeOf f13 := by
    dsimp only [τ₀]; rw [stdSimplex_δ_eq_map, ← Category.assoc, ← stdSimplex.map_comp]
    refine Eq.trans ?_ hf13; congr 1
    exact congrArg stdSimplex.map (by ext k; fin_cases k <;> rfl)
  have hf23_τ : stdSimplex.map (simplexEdge (1 : Fin 3) 2 (by decide)) ≫ τ₀ = catInfinityEdgeOf (𝟙 C₃.1) := by
    dsimp only [τ₀]; rw [stdSimplex_δ_eq_map, ← Category.assoc, ← stdSimplex.map_comp]
    refine Eq.trans ?_ hf23; congr 1
    exact congrArg stdSimplex.map (by ext k; fin_cases k <;> rfl)
  -- Step 2: Apply `catInfinity_threeSimplex_square_evalPoint σ h0` and identify all vertices/functors!
  obtain ⟨ha₂, ha₀, ha₁, ha₃, hha₂, hha₀, hha₁, hha₃, hSq⟩ :=
    catInfinity_threeSimplex_square_evalPoint σ h0
  have ha₃_id : ∃ w, ha₃.edge = (Edge.id w).edge := by
    rcases hδ3 with ⟨v, hv⟩
    rw [hha₃]
    have h0_3 : (SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 0) = qcPoint.{u} := by
      rw [hFace 3]; exact h0
    have h2_3 : (SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 2) =
        (SSet.yonedaEquiv σ).obj (thickObj 3 2) := by
      rw [hFace 3]; rfl
    let gMap := (eqToHom (by rw [h0_3, h2_3]) :
      ((SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
        (SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 2)) ⟶
      (qcPoint.{u} ⟶[SSet.{u + 2}] (SSet.yonedaEquiv σ).obj (thickObj 3 2))) ≫
      evalPointHom ((SSet.yonedaEquiv σ).obj (thickObj 3 2)) ≫
      L.map (catInfinity.homVertexEquiv ((SSet.yonedaEquiv σ).obj (thickObj 3 2))
        ((SSet.yonedaEquiv σ).obj (thickObj 3 3))
        (((SSet.yonedaEquiv σ).map (thickObj 3 2) (thickObj 3 3)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 3) 2 3 (by decide)))))
    refine ⟨gMap.app (op ⦋0⦌) v, ?_⟩
    change gMap.app (op ⦋1⦌) (twoSimplexHomEdge (stdSimplex.δ (3 : Fin 4) ≫ σ)).edge = _
    rw [hv]
    exact congrArg Edge.edge (Edge.map_id v gMap)
  -- Now transfer along `h1, h2, h3` (via `subst` in an abstract helper so every `eqToHom` vanishes!).
  have hTransfer : ∀ {D₁ D₂ D₃ : SmallQuasicategory.{u + 1}}
      (hT1 : (SSet.yonedaEquiv τ₀).obj (thickObj 2 0) = D₁)
      (hT3 : (SSet.yonedaEquiv τ₀).obj (thickObj 2 2) = D₃)
      (hD1 : D₁ = C₁) (hD2 : D₂ = C₃) (hD3 : D₃ = C₃)
      (g01 : qcPoint.{u}.1 ⟶ D₁.1) (g12 : D₁.1 ⟶ D₂.1) (g13 : D₁.1 ⟶ D₃.1) (g23 : D₂.1 ⟶ D₃.1)
      (hg01 : g01 ≫ eqToHom (congrArg Subtype.val hD1) = f01)
      (hg12 : eqToHom (congrArg Subtype.val hD1.symm) ≫ g12 ≫ eqToHom (congrArg Subtype.val hD2) = f12)
      (hg13 : eqToHom (congrArg Subtype.val hD1.symm) ≫ g13 ≫ eqToHom (congrArg Subtype.val hD3) = f13)
      (hg23 : eqToHom (congrArg Subtype.val hD2.symm) ≫ g23 ≫ eqToHom (congrArg Subtype.val hD3) = 𝟙 C₃.1)
      (θ_raw : mapHomotopyCategory (L.map g13) ≅ mapHomotopyCategory (L.map g12 ≫ L.map g23))
      (hθ_raw : ∀ a : (catInfinity.lift D₁) _⦋0⦌,
        ∃ e_a : Edge ((L.map g13).app (op ⦋0⦌) a) ((L.map g12 ≫ L.map g23).app (op ⦋0⦌) a),
          e_a.edge = (catInfinity.homInclusion D₁ D₃ ≫ evalAtVertex a (catInfinity.lift D₃)).app (op ⦋1⦌)
            ((eqToHom (by rw [hT1, hT3]) :
              ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
                (SSet.yonedaEquiv τ₀).obj (thickObj 2 2)) ⟶ (D₁ ⟶[SSet.{u + 2}] D₃)).app (op ⦋1⦌)
              (twoSimplexHomEdge τ₀).edge) ∧
          θ_raw.hom.app (HomotopyCategory.mk a) = homMk e_a)
      {u0 v0 v1 v2 : (catInfinity.lift D₃) _⦋0⦌}
      (k₂ : Edge u0 v0) (k₀ : Edge v0 v2) (k₁ : Edge u0 v1) (k₃ : Edge v1 v2)
      (hk₀ : k₀.edge = (catInfinity.homInclusion D₁ D₃ ≫
        evalAtVertex (ULift.up (g01.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) (catInfinity.lift D₃)).app (op ⦋1⦌)
        ((eqToHom (by rw [hT1, hT3]) :
          ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv τ₀).obj (thickObj 2 2)) ⟶ (D₁ ⟶[SSet.{u + 2}] D₃)).app (op ⦋1⦌)
          (twoSimplexHomEdge τ₀).edge))
      (hk₃ : ∃ w, k₃.edge = (Edge.id w).edge)
      (hSqK : homMk k₂ ≫ homMk k₀ = homMk k₁ ≫ homMk k₃),
      ∃ (θ : mapHomotopyCategory (L.map f13) ≅ mapHomotopyCategory (L.map f12))
        (u : (catInfinity.lift C₃) _⦋0⦌)
        (e₂ : Edge u ((L.map f13).app (op ⦋0⦌) x1))
        (e₁ : Edge u ((L.map f12).app (op ⦋0⦌) x1)),
        e₂.edge = (eqToHom (congrArg catInfinity.lift hD3)).app (op ⦋1⦌) k₂.edge ∧
        e₁.edge = (eqToHom (congrArg catInfinity.lift hD3)).app (op ⦋1⦌) k₁.edge ∧
        homMk e₂ ≫ θ.hom.app (HomotopyCategory.mk x1) = homMk e₁ := by
    rintro _ _ _ hT1 hT3 rfl rfl rfl g01 g12 g13 g23 hg01 hg12 hg13 hg23 θ_raw hθ_raw
      u0 v0 v1 v2 k₂ k₀ k₁ k₃ hk₀ ⟨w, hw⟩ hSqK
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg01 hg12 hg13 hg23
    subst hg01; subst hg12; subst hg13; subst hg23
    have hId : L.map g12 ≫ L.map (𝟙 _) = L.map g12 := by
      rw [L.map_id, Category.comp_id]
    let θ : mapHomotopyCategory (L.map g13) ≅ mapHomotopyCategory (L.map g12) :=
      θ_raw ≪≫ eqToIso (congrArg mapHomotopyCategory hId)
    obtain ⟨e_a, he_a, hθ_a⟩ := hθ_raw x1
    have hSame : e_a.edge = k₀.edge := he_a.trans hk₀.symm
    obtain rfl : v0 = (L.map g13).app (op ⦋0⦌) x1 := by rw [← k₀.src_eq, ← hSame, e_a.src_eq]
    obtain rfl : v2 = (L.map g12 ≫ L.map (𝟙 _)).app (op ⦋0⦌) x1 := by
      rw [← k₀.tgt_eq, ← hSame, e_a.tgt_eq]
    have hEqV1 : v1 = (L.map g12).app (op ⦋0⦌) x1 := by
      have h1w : v1 = w := k₃.src_eq.symm.trans (by rw [hw]; exact (Edge.id w).src_eq)
      have h2w : (L.map g12 ≫ L.map (𝟙 _)).app (op ⦋0⦌) x1 = w :=
        k₃.tgt_eq.symm.trans (by rw [hw]; exact (Edge.id w).tgt_eq)
      exact h1w.trans (h2w.symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hId (op ⦋0⦌)) x1))
    subst hEqV1
    have hk₃_id : homMk k₃ = eqToHom (by rw [hId]) :=
      (homMk_eq_id_of_edge_id k₃ hw).trans (eqToHom_trans _ _)
    have hk₀_eq : homMk k₀ = homMk e_a := congrArg homMk (Edge.ext hSame.symm)
    refine ⟨θ, u0, k₂, k₁, rfl, rfl, ?_⟩
    dsimp only [θ, Iso.trans_hom, NatTrans.comp_app]
    rw [hθ_a, ← hk₀_eq, ← Category.assoc, hSqK, hk₃_id, Category.assoc]
    have hCancel : eqToHom (by rw [hId] :
        HomotopyCategory.mk ((L.map g12).app (op ⦋0⦌) x1) =
        HomotopyCategory.mk ((L.map g12 ≫ L.map (𝟙 _)).app (op ⦋0⦌) x1)) ≫
        (eqToIso (congrArg mapHomotopyCategory hId)).hom.app (HomotopyCategory.mk x1) = 𝟙 _ := by
      generalize_proofs p1 p2
      have hApp : (eqToIso (congrArg mapHomotopyCategory hId)).hom.app (HomotopyCategory.mk x1) =
          eqToHom p1.symm := by
        cases hId; rfl
      rw [hApp, eqToHom_trans, eqToHom_refl]
    rw [hCancel, Category.comp_id]
  -- Apply `hTransfer`!
  have hg01 : catInfinity.homVertexEquiv qcPoint.{u} ((SSet.yonedaEquiv σ).obj (thickObj 3 1))
        ((eqToHom (by rw [h0]) : ((SSet.yonedaEquiv σ).obj (thickObj 3 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv σ).obj (thickObj 3 1)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] (SSet.yonedaEquiv σ).obj (thickObj 3 1))).app (op ⦋0⦌)
          (((SSet.yonedaEquiv σ).map (thickObj 3 0) (thickObj 3 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 3) 0 1 (by decide))))) ≫
        eqToHom (congrArg Subtype.val h1) = f01 := by
    have hV := simplex_edge_homVertexEquiv_of_catInfinityEdgeOf f01 σ 0 1 (by decide) h0 h1 hf01
    have hCast : ∀ {D : SmallQuasicategory.{u + 1}} (hD : D = C₁)
        (v : (qcPoint.{u} ⟶[SSet.{u + 2}] D) _⦋0⦌),
        catInfinity.homVertexEquiv qcPoint.{u} D v ≫ eqToHom (congrArg Subtype.val hD) =
        catInfinity.homVertexEquiv qcPoint.{u} C₁ ((eqToHom (by rw [hD]) :
          (qcPoint.{u} ⟶[SSet.{u + 2}] D) ⟶ (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌) v) := by
      rintro _ rfl v; simp
    rw [hCast h1]; refine Eq.trans ?_ hV; congr 1
    have hEq2 : (eqToHom (by rw [h0]) :
          ((SSet.yonedaEquiv σ).obj (thickObj 3 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv σ).obj (thickObj 3 1)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] (SSet.yonedaEquiv σ).obj (thickObj 3 1))) ≫
        (eqToHom (by rw [h1]) :
          (qcPoint.{u} ⟶[SSet.{u + 2}] (SSet.yonedaEquiv σ).obj (thickObj 3 1)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)) =
        eqToHom (by rw [h0, h1]) := eqToHom_trans _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hEq2 (op ⦋0⦌)) _
  have hCast2 : ∀ {A₁ B₁ A₂ B₂ : SmallQuasicategory.{u + 1}} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (v : (A₁ ⟶[SSet.{u + 2}] B₁) _⦋0⦌),
      eqToHom (congrArg Subtype.val hA.symm) ≫ catInfinity.homVertexEquiv A₁ B₁ v ≫
        eqToHom (congrArg Subtype.val hB) =
      catInfinity.homVertexEquiv A₂ B₂ ((eqToHom (by rw [hA, hB]) :
        (A₁ ⟶[SSet.{u + 2}] B₁) ⟶ (A₂ ⟶[SSet.{u + 2}] B₂)).app (op ⦋0⦌) v) := by
    rintro _ _ _ _ rfl rfl v; simp
  have hg12 : eqToHom (congrArg Subtype.val h1'.symm) ≫
      catInfinity.homVertexEquiv ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0))
        ((SSet.yonedaEquiv τ₀).obj (thickObj 2 1))
        (((SSet.yonedaEquiv τ₀).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide)))) ≫
      eqToHom (congrArg Subtype.val h2') = f12 :=
    (hCast2 h1' h2' _).trans
      (simplex_edge_homVertexEquiv_of_catInfinityEdgeOf f12 τ₀ 0 1 (by decide) h1' h2' hf12_τ)
  have hg13 : eqToHom (congrArg Subtype.val h1'.symm) ≫
      catInfinity.homVertexEquiv ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0))
        ((SSet.yonedaEquiv τ₀).obj (thickObj 2 2))
        (((SSet.yonedaEquiv τ₀).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide)))) ≫
      eqToHom (congrArg Subtype.val h3') = f13 :=
    (hCast2 h1' h3' _).trans
      (simplex_edge_homVertexEquiv_of_catInfinityEdgeOf f13 τ₀ 0 2 (by decide) h1' h3' hf13_τ)
  have hg23 : eqToHom (congrArg Subtype.val h2'.symm) ≫
      catInfinity.homVertexEquiv ((SSet.yonedaEquiv τ₀).obj (thickObj 2 1))
        ((SSet.yonedaEquiv τ₀).obj (thickObj 2 2))
        (((SSet.yonedaEquiv τ₀).map (thickObj 2 1) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 1 2 (by decide)))) ≫
      eqToHom (congrArg Subtype.val h3') = 𝟙 C₃.1 :=
    (hCast2 h2' h3' _).trans
      (simplex_edge_homVertexEquiv_of_catInfinityEdgeOf (𝟙 C₃.1) τ₀ 1 2 (by decide) h2' h3' hf23_τ)
  have hD1_eq : (SSet.yonedaEquiv τ₀).obj (thickObj 2 0) = (SSet.yonedaEquiv σ).obj (thickObj 3 1) := by
    rw [hFace 0]; rfl
  have hD3_eq : (SSet.yonedaEquiv τ₀).obj (thickObj 2 2) = (SSet.yonedaEquiv σ).obj (thickObj 3 3) := by
    rw [hFace 0]; rfl
  have hθ_cast : ∀ a : (catInfinity.lift ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0))) _⦋0⦌,
      ∃ e_a : Edge _ _,
        e_a.edge = (catInfinity.homInclusion _ _ ≫ evalAtVertex a _).app (op ⦋1⦌)
          ((eqToHom rfl :
            ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
              (SSet.yonedaEquiv τ₀).obj (thickObj 2 2)) ⟶
            ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
              (SSet.yonedaEquiv τ₀).obj (thickObj 2 2))).app (op ⦋1⦌)
            (twoSimplexHomEdge τ₀).edge) ∧
        θ₀.hom.app (HomotopyCategory.mk a) = homMk e_a := by
    intro a
    obtain ⟨e_a, he_a, hθ_a⟩ := hθ₀ a
    exact ⟨e_a, by simpa only [eqToHom_refl, NatTrans.id_app, types_id_apply] using he_a, hθ_a⟩
  -- Cast `ha₂, ha₀, ha₁, ha₃` from `catInfinity.lift (G.obj 3)` to `catInfinity.lift (τ₀.obj 2)` (defeq via `hFace 0`!)
  have hG0 : ∀ {A' B' : SmallQuasicategory.{u + 1}} (hA : A' = (SSet.yonedaEquiv σ).obj (thickObj 3 1))
      (hB : B' = (SSet.yonedaEquiv σ).obj (thickObj 3 3)),
      ∃ (θ : mapHomotopyCategory (L.map f13) ≅ mapHomotopyCategory (L.map f12))
        (u : (catInfinity.lift C₃) _⦋0⦌)
        (e₂ : Edge u ((L.map f13).app (op ⦋0⦌) x1))
        (e₁ : Edge u ((L.map f12).app (op ⦋0⦌) x1)),
        e₂.edge = (evalPointHom C₃).app (op ⦋1⦌)
          (twoSimplexHomEdge1 (stdSimplex.δ (2 : Fin 4) ≫ σ)
            (by rw [hFace 2]; exact h0) (by rw [hFace 2]; exact h3)) ∧
        e₁.edge = (evalPointHom C₃).app (op ⦋1⦌)
          (twoSimplexHomEdge1 (stdSimplex.δ (1 : Fin 4) ≫ σ)
            (by rw [hFace 1]; exact h0) (by rw [hFace 1]; exact h3)) ∧
        homMk e₂ ≫ θ.hom.app (HomotopyCategory.mk x1) = homMk e₁ := by
    intro A' B' hA hB
    -- Direct application of `hTransfer` using `hD1_eq` and `hD3_eq`!
    have hEqEdge (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
        (h0t : (SSet.yonedaEquiv τ).obj (thickObj 2 0) = qcPoint.{u})
        (h2t : (SSet.yonedaEquiv τ).obj (thickObj 2 2) = (SSet.yonedaEquiv σ).obj (thickObj 3 3)) :
        (eqToHom (congrArg catInfinity.lift h3)).app (op ⦋1⦌)
          ((evalPointHom ((SSet.yonedaEquiv σ).obj (thickObj 3 3))).app (op ⦋1⦌)
            (twoSimplexHomEdge1 τ h0t h2t)) =
        (evalPointHom C₃).app (op ⦋1⦌) (twoSimplexHomEdge1 τ h0t (h2t.trans h3)) := by
      generalize_proofs; subst h3; simp
    -- Transport `θ₀`, `hθ₀`, `hg12`, `hg13`, `hg23` across `hD1_eq, hD3_eq` (both are `rfl` after `hFace 0`)!
    have hGoal : ∀ {D₁ D₂ D₃ : SmallQuasicategory.{u + 1}}
        (e1 : D₁ = (SSet.yonedaEquiv σ).obj (thickObj 3 1))
        (e2 : D₂ = (SSet.yonedaEquiv σ).obj (thickObj 3 2))
        (e3 : D₃ = (SSet.yonedaEquiv σ).obj (thickObj 3 3))
        (hT1 : (SSet.yonedaEquiv τ₀).obj (thickObj 2 0) = D₁)
        (hT3 : (SSet.yonedaEquiv τ₀).obj (thickObj 2 2) = D₃)
        (hD1 : D₁ = C₁) (hD2 : D₂ = C₃) (hD3 : D₃ = C₃)
        (g12 : D₁.1 ⟶ D₂.1) (g13 : D₁.1 ⟶ D₃.1) (g23 : D₂.1 ⟶ D₃.1)
        (hg12' : eqToHom (congrArg Subtype.val hD1.symm) ≫ g12 ≫ eqToHom (congrArg Subtype.val hD2) = f12)
        (hg13' : eqToHom (congrArg Subtype.val hD1.symm) ≫ g13 ≫ eqToHom (congrArg Subtype.val hD3) = f13)
        (hg23' : eqToHom (congrArg Subtype.val hD2.symm) ≫ g23 ≫ eqToHom (congrArg Subtype.val hD3) = 𝟙 C₃.1)
        (θ_r : mapHomotopyCategory (L.map g13) ≅ mapHomotopyCategory (L.map g12 ≫ L.map g23))
        (hθ_r : ∀ a : (catInfinity.lift D₁) _⦋0⦌,
          ∃ e_a : Edge ((L.map g13).app (op ⦋0⦌) a) ((L.map g12 ≫ L.map g23).app (op ⦋0⦌) a),
            e_a.edge = (catInfinity.homInclusion D₁ D₃ ≫ evalAtVertex a (catInfinity.lift D₃)).app (op ⦋1⦌)
              ((eqToHom (by rw [hT1, hT3]) :
                ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
                  (SSet.yonedaEquiv τ₀).obj (thickObj 2 2)) ⟶ (D₁ ⟶[SSet.{u + 2}] D₃)).app (op ⦋1⦌)
                (twoSimplexHomEdge τ₀).edge) ∧
            θ_r.hom.app (HomotopyCategory.mk a) = homMk e_a),
        ∃ (θ : mapHomotopyCategory (L.map f13) ≅ mapHomotopyCategory (L.map f12))
          (u : (catInfinity.lift C₃) _⦋0⦌)
          (e₂ : Edge u ((L.map f13).app (op ⦋0⦌) x1))
          (e₁ : Edge u ((L.map f12).app (op ⦋0⦌) x1)),
          e₂.edge = (evalPointHom C₃).app (op ⦋1⦌)
            (twoSimplexHomEdge1 (stdSimplex.δ (2 : Fin 4) ≫ σ)
              (by rw [hFace 2]; exact h0) (by rw [hFace 2]; exact h3)) ∧
          e₁.edge = (evalPointHom C₃).app (op ⦋1⦌)
            (twoSimplexHomEdge1 (stdSimplex.δ (1 : Fin 4) ≫ σ)
              (by rw [hFace 1]; exact h0) (by rw [hFace 1]; exact h3)) ∧
          homMk e₂ ≫ θ.hom.app (HomotopyCategory.mk x1) = homMk e₁ := by
      rintro _ _ _ rfl rfl rfl hT1 hT3 hD1 hD2 hD3 g12 g13 g23 hg12' hg13' hg23' θ_r hθ_r
      obtain ⟨θ, u, e₂, e₁, he₂, he₁, hEq⟩ := hTransfer hT1 hT3 hD1 hD2 hD3 _ g12 g13 g23
        hg01 hg12' hg13' hg23' θ_r hθ_r ha₂ ha₀ ha₁ ha₃ hha₀ ha₃_id hSq
      exact ⟨θ, u, e₂, e₁, he₂.trans (by rw [hha₂]; exact hEqEdge _ _ _),
        he₁.trans (by rw [hha₁]; exact hEqEdge _ _ _), hEq⟩
    exact hGoal hD1_eq (by rw [hFace 0]; rfl) hD3_eq rfl rfl h1' h2' h3' _ _ _ hg12 hg13 hg23 θ₀ hθ_cast
  exact hG0 rfl rfl

/-- The two triangles `(0,0)≤(0,1)≤(1,1)` and `(0,0)≤(1,0)≤(1,1)` of `SqPoset`. -/
private def sqPosetTriU : ULift.{v} (Fin 3) →o SqPoset.{v} where
  toFun i := match i.down with
    | 0 => sqBot
    | 1 => sqTopRight
    | 2 => sqTop
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    have h : a ≤ b := hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact sqBot_le _
    · exact sqBot_le _
    · exact False.elim ((by decide : ¬ ((1 : Fin 3) ≤ 0)) h)
    · exact le_rfl
    · exact Prod.le_def.2 ⟨Fin.zero_le _, le_rfl⟩
    · exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 0)) h)
    · exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 1)) h)
    · exact le_rfl

private def sqPosetTriD : ULift.{v} (Fin 3) →o SqPoset.{v} where
  toFun i := match i.down with
    | 0 => sqBot
    | 1 => sqBotLeft
    | 2 => sqTop
  monotone' a b hab := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    have h : a ≤ b := hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact sqBot_le _
    · exact sqBot_le _
    · exact False.elim ((by decide : ¬ ((1 : Fin 3) ≤ 0)) h)
    · exact le_rfl
    · exact Prod.le_def.2 ⟨le_rfl, Fin.zero_le _⟩
    · exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 0)) h)
    · exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 1)) h)
    · exact le_rfl

private abbrev sqPosetInclTriU : (Δ[2] : SSet.{v}) ⟶ nerve SqPoset.{v} :=
  (stdSimplex.isoNerve.{v} 2).hom ≫ nerveMap sqPosetTriU.monotone.functor

private abbrev sqPosetInclTriD : (Δ[2] : SSet.{v}) ⟶ nerve SqPoset.{v} :=
  (stdSimplex.isoNerve.{v} 2).hom ≫ nerveMap sqPosetTriD.monotone.functor

set_option maxHeartbeats 2000000 in
/-- **`SqPoset` 3-simplex comparison (`hd₀ ≫ h_w0(1) = ha₂_U ≫ θ_P(U')`):**
For any vertex `x_Q : (simplicialOvercategory (sqDiagram p_U U' δ_U)) _⦋0⦌` over `op C_U` whose
`sqBot` restriction is the constant identity edge on `op C_U` and whose `sqTopRight` restriction
is `edgePosetDiagram p_U`, there exist homotopy natural isomorphisms
`θ_P : Ho(L.map p_U) ≅ Ho(L.map p_U)` and
`h_w0 : Ho(L.map (fiberVertexFunctor qcArrow C_U w₀)) ≅ Ho(L.map (SSet.yonedaEquiv.symm δ_U.edge))`
relating the `sqPosetInclD` 2-cell `hd₀` and the `sqPosetInclU` 2-cell `ha₂_U` in `Ho(L.obj C_U)`! -/
private theorem sqPoset_hd0_comp_hw0_eq_ha2
    {X_qc C_U : SmallQuasicategory.{u + 1}}
    (p_U : X_qc.1 ⟶ C_U.1) (U' : X_qc.1 _⦋0⦌) {o_U : C_U.1 _⦋0⦌}
    (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U'))
    (x_Q : (simplicialOvercategory (sqDiagram p_U U' δ_U)) _⦋0⦌)
    (hx_proj : (simplicialOvercategoryProjection (sqDiagram p_U U' δ_U)).app (op ⦋0⦌) x_Q =
      coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))
    (hBot : overcategoryVertexEdgeMap ((simplicialOvercategoryRestrict
        (SSet.const (nerveEquiv.symm sqBot.{u + 2}))
        (by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
          rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl) :
        simplicialOvercategory (sqDiagram p_U U' δ_U) ⟶
          simplicialOvercategory (SSet.const (coherentNerveVertex
            (show ambientOppositeQuasicategories.{u + 1} from op C_U)))).app (op ⦋0⦌) x_Q) =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)))
    (hTopRight : overcategoryVertexEdgeMap ((simplicialOvercategoryRestrict
        (SSet.const (nerveEquiv.symm sqTopRight.{u + 2}))
        (by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
          rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl) :
        simplicialOvercategory (sqDiagram p_U U' δ_U) ⟶
          simplicialOvercategory (SSet.const (coherentNerveVertex
            (show ambientOppositeQuasicategories.{u + 1} from op X_qc)))).app (op ⦋0⦌) x_Q) =
      edgePosetDiagram p_U)
    (w₀ : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌)
    (hw₀ : (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)))).app (op ⦋0⦌) w₀ =
      (simplicialOvercategoryRestrict (SSet.const (nerveEquiv.symm sqBotLeft.{u + 2}))
        (by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
          rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl) :
        simplicialOvercategory (sqDiagram p_U U' δ_U) ⟶
          simplicialOvercategory (SSet.const (coherentNerveVertex
            (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})))).app (op ⦋0⦌) x_Q) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let f_w0 : qcArrow.{u}.1 ⟶ C_U.1 := fiberVertexFunctor qcArrow.{u} C_U w₀
    let x_U : (simplicialOvercategory (edgePosetDiagram (A := qcPoint.{u}) (B := X_qc) (SSet.const U'))) _⦋0⦌ :=
      (simplicialOvercategoryRestrict sqPosetInclU
        (by
          have h1 : sqPosetInclU.{u + 2} = lPosetInclU ≫ nerveMap lPosetToSq.monotone.functor := by
            dsimp only [sqPosetInclU, lPosetInclU]; rw [Category.assoc, nerveMap_comp_eq]; rfl
          rw [h1, Category.assoc]; exact sqDiagram_restrict_U p_U U' δ_U)).app (op ⦋0⦌) x_Q
    let x_D : (simplicialOvercategory (edgePosetDiagram (A := qcPoint.{u}) (B := qcArrow.{u})
        (stdSimplex.δ (0 : Fin 2)))) _⦋0⦌ :=
      (simplicialOvercategoryRestrict sqPosetInclD
        (by
          have h1 : sqPosetInclD.{u + 2} = lPosetInclD ≫ nerveMap lPosetToSq.monotone.functor := by
            dsimp only [sqPosetInclD, lPosetInclD]; rw [Category.assoc, nerveMap_comp_eq]; rfl
          rw [h1, Category.assoc]; exact sqDiagram_restrict_D p_U U' δ_U)).app (op ⦋0⦌) x_Q
    let τ_U : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      opTwoSimplex ((simplicialJoinStdIso.{u + 2} 0 1).inv ≫
        (simplicialOvercategoryHomEquiv _ (Δ[0] : SSet.{u + 2}) (SSet.const x_U)).val)
    let τ_D : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      opTwoSimplex ((simplicialJoinStdIso.{u + 2} 0 1).inv ≫
        (simplicialOvercategoryHomEquiv _ (Δ[0] : SSet.{u + 2}) (SSet.const x_D)).val)
    ∃ (θ_P : mapHomotopyCategory (L.map p_U) ≅ mapHomotopyCategory (L.map p_U))
      (h_w0 : mapHomotopyCategory (L.map f_w0) ≅
        mapHomotopyCategory (L.map (SSet.yonedaEquiv.symm δ_U.edge)))
      (h0_U : (SSet.yonedaEquiv τ_U).obj (thickObj 2 0) = qcPoint.{u})
      (h2_U : (SSet.yonedaEquiv τ_U).obj (thickObj 2 2) = C_U)
      (h0_D : (SSet.yonedaEquiv τ_D).obj (thickObj 2 0) = qcPoint.{u})
      (h2_D : (SSet.yonedaEquiv τ_D).obj (thickObj 2 2) = C_U)
      (u : (catInfinity.lift C_U) _⦋0⦌)
      (e_D : Edge u ((L.map f_w0).app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 1))))
      (e_U : Edge u ((L.map p_U).app (op ⦋0⦌) (ULift.up U'))),
      e_D.edge = (evalPointHom C_U).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_D h0_D h2_D) ∧
      e_U.edge = (evalPointHom C_U).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_U h0_U h2_U) ∧
      homMk e_D ≫ h_w0.hom.app (HomotopyCategory.mk (ULift.up (stdSimplex.obj₀Equiv.symm 1))) ≫
        eqToHom (congrArg (fun z : C_U.1 _⦋0⦌ ↦
            HomotopyCategory.mk (X := catInfinity.lift C_U) (ULift.up.{u + 2, u + 1} z)) (by
          change (SSet.yonedaEquiv.symm δ_U.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
            p_U.app (op ⦋0⦌) U'
          have h0 := (edge_map_src_tgt (𝟙 C_U.1) δ_U).2
          simpa only [Category.comp_id, NatTrans.id_app, types_id_apply] using h0)) =
      homMk e_U ≫ θ_P.hom.app (HomotopyCategory.mk (ULift.up U')) := by
  intro L f_w0 x_U x_D τ_U τ_D
  have := C_U.2
  have : (catInfinity.lift C_U).Quasicategory := (quasicategory_ulift_iff C_U.1).2 inferInstance
  -- Build the two 3-simplices `σ_U` and `σ_D` by restricting `x_Q` along `sqPosetInclTriU` and `sqPosetInclTriD`!
  let aQ := (simplicialOvercategoryHomEquiv (sqDiagram p_U U' δ_U) (Δ[0] : SSet.{u + 2}) (SSet.const x_Q))
  let σ_U_amb : (Δ[3] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (simplicialJoinStdIso.{u + 2} 0 2).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ sqPosetInclTriU) ≫ aQ.val
  let σ_D_amb : (Δ[3] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (simplicialJoinStdIso.{u + 2} 0 2).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ sqPosetInclTriD) ≫ aQ.val
  let σ_U : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := opThreeSimplex σ_U_amb
  let σ_D : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := opThreeSimplex σ_D_amb
  -- Generic vertex & edge & face evaluators for `σ_amb = joinIso(0,2).inv ≫ (1 ×ₘ incl) ≫ aQ.val`:
  have hTri_obj0 (incl : (Δ[2] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2}) :
      (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 0 2).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ incl) ≫ aQ.val)).obj (thickObj 3 0) =
      op C_U := by
    apply coherentNerve_obj_eq_of_const
    have hInl : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 4)) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[3]) ≫
        (simplicialJoinStdIso.{u + 2} 0 2).inv = simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[2] := by
      rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 0 2).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← Category.assoc, hInl, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
      ← simplicialOvercategoryProjection_homEquiv, SSet.const_comp, hx_proj]
  have hTri_objR (incl : (Δ[2] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2}) (k : Fin 3)
      (A : SmallQuasicategory.{u + 1})
      (hA : (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) ≫
        incl ≫ sqDiagram p_U U' δ_U =
        SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) :
      (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 0 2).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ incl) ≫ aQ.val)).obj (thickObj 3 k.succ) =
      op A := by
    apply coherentNerve_obj_eq_of_const
    have hInr : (SSet.const (stdSimplex.obj₀Equiv.symm k.succ) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[3]) ≫
        (simplicialJoinStdIso.{u + 2} 0 2).inv =
        (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) ≫
          simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[2] := by
      rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 0 2).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.assoc, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases k <;> fin_cases j <;> rfl
    rw [← Category.assoc, hInr, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.assoc, aQ.property, hA]
  have hTri_edge0 (incl : (Δ[2] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2}) (k : Fin 3) :
      stdSimplex.map (simplexEdge (0 : Fin 4) k.succ (Fin.zero_le _)) ≫
        (simplicialJoinStdIso.{u + 2} 0 2).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ incl) ≫ aQ.val =
      (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ
          ((SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) ≫ incl)) ≫ aQ.val := by
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ k)
    rw [CategoryTheory.Functor.map_id] at hNat
    have hMap : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ k) =
        simplexEdge (0 : Fin 4) k.succ (Fin.zero_le _) := by
      ext t; fin_cases k <;> fin_cases t <;> rfl
    have hConst : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k) =
        (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [hMap, hConst] at hNat
    have hNat' : stdSimplex.map (simplexEdge (0 : Fin 4) k.succ (Fin.zero_le _)) ≫
        (simplicialJoinStdIso.{u + 2} 0 2).inv =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ
            (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2])) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 2} 0 0)).2 hNat.symm
    rw [← Category.assoc, hNat', Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← simplicialJoinBifunctor.map_comp]
    congr 2
  have hTri_edgeR (incl : (Δ[2] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2}) (a b : Fin 3) (hab : a ≤ b) :
      stdSimplex.map (simplexEdge a.succ b.succ (Fin.succ_le_succ_iff.2 hab)) ≫
        (simplicialJoinStdIso.{u + 2} 0 2).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ incl) ≫ aQ.val =
      stdSimplex.map (simplexEdge a b hab) ≫ incl ≫ sqDiagram p_U U' δ_U := by
    have hInr : stdSimplex.map (simplexEdge a.succ b.succ (Fin.succ_le_succ_iff.2 hab)) ≫
        (simplicialJoinStdIso.{u + 2} 0 2).inv =
        stdSimplex.map (simplexEdge a b hab) ≫ simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[2] := by
      rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 0 2).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.assoc, simplicialJoinStdIso_inr, ← stdSimplex.map_comp]
      exact congrArg stdSimplex.map (by ext t; fin_cases a <;> fin_cases b <;> fin_cases t <;> rfl)
    rw [← Category.assoc, hInr, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.assoc, aQ.property]
  have hTri_δ0 (incl : (Δ[2] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2}) :
      stdSimplex.δ (0 : Fin 4) ≫ (simplicialJoinStdIso.{u + 2} 0 2).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ incl) ≫ aQ.val =
      incl ≫ sqDiagram p_U U' δ_U := by
    have hInr : stdSimplex.δ (0 : Fin 4) ≫ (simplicialJoinStdIso.{u + 2} 0 2).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[2] := by
      rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 0 2).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, hInr, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, aQ.property]
  have hTri_δR (incl : (Δ[2] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2}) (k : Fin 3) :
      stdSimplex.δ k.succ ≫ (simplicialJoinStdIso.{u + 2} 0 2).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ incl) ≫ aQ.val =
      (simplicialJoinStdIso.{u + 2} 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (stdSimplex.δ k ≫ incl)) ≫ aQ.val := by
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ k)
    rw [CategoryTheory.Functor.map_id] at hNat
    have hMap : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ k) =
        SimplexCategory.δ k.succ := by ext j; fin_cases k <;> fin_cases j <;> rfl
    rw [hMap] at hNat
    have hNat' : stdSimplex.δ k.succ ≫ (simplicialJoinStdIso.{u + 2} 0 2).inv =
        (simplicialJoinStdIso.{u + 2} 0 1).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ k) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 2} 0 1)).2 hNat.symm
    rw [← Category.assoc, hNat', Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← simplicialJoinBifunctor.map_comp]
    congr 2
  -- Helper: evaluate `overcategoryVertexEdgeMap` of restriction to a vertex `q` of `SqPoset`:
  have hResVtx (q : SqPoset.{u + 2}) (A : SmallQuasicategory.{u + 1})
      (hq : SSet.const (nerveEquiv.symm q) ≫ sqDiagram p_U U' δ_U =
        SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) :
      overcategoryVertexEdgeMap ((simplicialOvercategoryRestrict
        (SSet.const (nerveEquiv.symm q)) hq).app (op ⦋0⦌) x_Q) =
      (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.const (nerveEquiv.symm q)) ≫ aQ.val := by
    dsimp only [overcategoryVertexEdgeMap]
    congr 1
    rw [simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero,
      ← SSet.const_comp, simplicialOvercategoryHomEquiv_restrict]
  have hSqBot : (SSet.const (nerveEquiv.symm sqBot.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2}) ≫
      sqDiagram p_U U' δ_U =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  have hSqTopRight : (SSet.const (nerveEquiv.symm sqTopRight.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2}) ≫
      sqDiagram p_U U' δ_U =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op X_qc)) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  have hSqBotLeft : (SSet.const (nerveEquiv.symm sqBotLeft.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2}) ≫
      sqDiagram p_U U' δ_U =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  -- Apply `threeSimplex_evalPoint_natIso_of_id_δ3` to `σ_U`!
  have hU_obj0 : (SSet.yonedaEquiv σ_U).obj (thickObj 3 0) = qcPoint.{u} := by
    rw [opThreeSimplex_obj]; change ((SSet.yonedaEquiv σ_U_amb).obj (thickObj 3 (2 : Fin 3).succ)).unop = qcPoint.{u}
    dsimp only [σ_U_amb]
    rw [hTri_objR sqPosetInclTriU 2 qcPoint.{u} (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl)]
  have hU_obj1 : (SSet.yonedaEquiv σ_U).obj (thickObj 3 1) = X_qc := by
    rw [opThreeSimplex_obj]; change ((SSet.yonedaEquiv σ_U_amb).obj (thickObj 3 (1 : Fin 3).succ)).unop = X_qc
    dsimp only [σ_U_amb]
    rw [hTri_objR sqPosetInclTriU 1 X_qc (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl)]
  have hU_obj2 : (SSet.yonedaEquiv σ_U).obj (thickObj 3 2) = C_U := by
    rw [opThreeSimplex_obj]; change ((SSet.yonedaEquiv σ_U_amb).obj (thickObj 3 (0 : Fin 3).succ)).unop = C_U
    dsimp only [σ_U_amb]
    rw [hTri_objR sqPosetInclTriU 0 C_U (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl)]
  have hU_obj3 : (SSet.yonedaEquiv σ_U).obj (thickObj 3 3) = C_U := by
    rw [opThreeSimplex_obj]; change ((SSet.yonedaEquiv σ_U_amb).obj (thickObj 3 0)).unop = C_U
    dsimp only [σ_U_amb]
    rw [hTri_obj0 sqPosetInclTriU]
  have hU_f01 : stdSimplex.map (simplexEdge (0 : Fin 4) 1 (by decide)) ≫ σ_U =
      catInfinityEdgeOf (C := qcPoint.{u}) (D := X_qc) (SSet.const U') := by
    rw [opThreeSimplex_edge σ_U_amb 0 1 (by decide)]
    have hE := hTri_edgeR sqPosetInclTriU 1 2 (by decide)
    have hEq : stdSimplex.map (simplexEdge (1 : Fin 3) 2 (by decide)) ≫ sqPosetInclTriU =
        lPosetInclU ≫ nerveMap lPosetToSq.monotone.functor := by
      apply SSet.yonedaEquiv.injective; apply nerve.ext_of_isThin; funext i; fin_cases i <;> rfl
    change opOneSimplex (stdSimplex.map _ ≫ σ_U_amb) = _
    dsimp only [σ_U_amb]
    rw [show simplexEdge (1 : Fin 4).rev (0 : Fin 4).rev _ = simplexEdge (1 : Fin 3).succ (2 : Fin 3).succ _ from rfl,
      hE, ← Category.assoc, hEq, Category.assoc, sqDiagram_restrict_U]
    exact edgePosetDiagram_eq_opEdge (A := qcPoint.{u}) (B := X_qc) (SSet.const U')
  have hU_f12 : stdSimplex.map (simplexEdge (1 : Fin 4) 2 (by decide)) ≫ σ_U = catInfinityEdgeOf p_U := by
    rw [opThreeSimplex_edge σ_U_amb 1 2 (by decide)]
    have hE := hTri_edgeR sqPosetInclTriU 0 1 (by decide)
    have hEq : stdSimplex.map (simplexEdge (0 : Fin 3) 1 (by decide)) ≫ sqPosetInclTriU = sqPosetInclP := by
      apply SSet.yonedaEquiv.injective; apply nerve.ext_of_isThin; funext i; fin_cases i <;> rfl
    change opOneSimplex (stdSimplex.map _ ≫ σ_U_amb) = _
    dsimp only [σ_U_amb]
    rw [show simplexEdge (2 : Fin 4).rev (1 : Fin 4).rev _ = simplexEdge (0 : Fin 3).succ (1 : Fin 3).succ _ from rfl,
      hE, ← Category.assoc, hEq, sqDiagram_restrict_P]
    exact edgePosetDiagram_eq_opEdge p_U
  have hU_f13 : stdSimplex.map (simplexEdge (1 : Fin 4) 3 (by decide)) ≫ σ_U = catInfinityEdgeOf p_U := by
    rw [opThreeSimplex_edge σ_U_amb 1 3 (by decide)]
    have hE := hTri_edge0 sqPosetInclTriU 1
    have hPt : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) ≫
        sqPosetInclTriU = SSet.const (nerveEquiv.symm sqTopRight.{u + 2}) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply nerve.ext_of_isThin; funext i; fin_cases i; rfl
    change opOneSimplex (stdSimplex.map _ ≫ σ_U_amb) = _
    dsimp only [σ_U_amb]
    rw [show simplexEdge (3 : Fin 4).rev (1 : Fin 4).rev _ = simplexEdge (0 : Fin 4) (1 : Fin 3).succ _ from rfl,
      hE, hPt, ← hResVtx sqTopRight X_qc hSqTopRight, hTopRight]
    exact edgePosetDiagram_eq_opEdge p_U
  have hU_f23 : stdSimplex.map (simplexEdge (2 : Fin 4) 3 (by decide)) ≫ σ_U = catInfinityEdgeOf (𝟙 C_U.1) := by
    rw [opThreeSimplex_edge σ_U_amb 2 3 (by decide)]
    have hE := hTri_edge0 sqPosetInclTriU 0
    have hPt : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) ≫
        sqPosetInclTriU = SSet.const (nerveEquiv.symm sqBot.{u + 2}) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply nerve.ext_of_isThin; funext i; fin_cases i; rfl
    change opOneSimplex (stdSimplex.map _ ≫ σ_U_amb) = _
    dsimp only [σ_U_amb]
    rw [show simplexEdge (3 : Fin 4).rev (2 : Fin 4).rev _ = simplexEdge (0 : Fin 4) (0 : Fin 3).succ _ from rfl,
      hE, hPt, ← hResVtx sqBot C_U hSqBot, hBot]
    exact opOneSimplex_const C_U
  have hU_δ3 : ∃ v, (twoSimplexHomEdge (stdSimplex.δ (3 : Fin 4) ≫ σ_U)).edge = (Edge.id v).edge := by
    rw [opThreeSimplex_face, show (3 : Fin 4).rev = 0 from rfl]; dsimp only [σ_U_amb]; rw [hTri_δ0]
    exact opTwoSimplex_ordinary_twoSimplexHomEdge_id (A := qcPoint.{u}) (B := C_U)
      (sqPosetInclTriU ≫ nerveMap (sqFunctor p_U U' δ_U)) rfl rfl
  obtain ⟨θ_P, uU, eU_raw, eDiagU, heU_raw, heDiagU, hEqU⟩ :=
    threeSimplex_evalPoint_natIso_of_id_δ3 σ_U hU_obj0 hU_obj1 hU_obj2 hU_obj3
      (SSet.const U') p_U p_U hU_f01 hU_f12 hU_f13 hU_f23 hU_δ3
  -- Apply `threeSimplex_evalPoint_natIso_of_id_δ3` to `σ_D`!
  have hD_obj0 : (SSet.yonedaEquiv σ_D).obj (thickObj 3 0) = qcPoint.{u} := by
    rw [opThreeSimplex_obj]; change ((SSet.yonedaEquiv σ_D_amb).obj (thickObj 3 (2 : Fin 3).succ)).unop = qcPoint.{u}
    dsimp only [σ_D_amb]
    rw [hTri_objR sqPosetInclTriD 2 qcPoint.{u} (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl)]
  have hD_obj1 : (SSet.yonedaEquiv σ_D).obj (thickObj 3 1) = qcArrow.{u} := by
    rw [opThreeSimplex_obj]; change ((SSet.yonedaEquiv σ_D_amb).obj (thickObj 3 (1 : Fin 3).succ)).unop = qcArrow.{u}
    dsimp only [σ_D_amb]
    rw [hTri_objR sqPosetInclTriD 1 qcArrow.{u} (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl)]
  have hD_obj2 : (SSet.yonedaEquiv σ_D).obj (thickObj 3 2) = C_U := by
    rw [opThreeSimplex_obj]; change ((SSet.yonedaEquiv σ_D_amb).obj (thickObj 3 (0 : Fin 3).succ)).unop = C_U
    dsimp only [σ_D_amb]
    rw [hTri_objR sqPosetInclTriD 0 C_U (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl)]
  have hD_obj3 : (SSet.yonedaEquiv σ_D).obj (thickObj 3 3) = C_U := by
    rw [opThreeSimplex_obj]; change ((SSet.yonedaEquiv σ_D_amb).obj (thickObj 3 0)).unop = C_U
    dsimp only [σ_D_amb]
    rw [hTri_obj0 sqPosetInclTriD]
  have hD_f01 : stdSimplex.map (simplexEdge (0 : Fin 4) 1 (by decide)) ≫ σ_D =
      catInfinityEdgeOf (C := qcPoint.{u}) (D := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2)) := by
    rw [opThreeSimplex_edge σ_D_amb 0 1 (by decide)]
    have hE := hTri_edgeR sqPosetInclTriD 1 2 (by decide)
    have hEq : stdSimplex.map (simplexEdge (1 : Fin 3) 2 (by decide)) ≫ sqPosetInclTriD =
        lPosetInclD ≫ nerveMap lPosetToSq.monotone.functor := by
      apply SSet.yonedaEquiv.injective; apply nerve.ext_of_isThin; funext i; fin_cases i <;> rfl
    change opOneSimplex (stdSimplex.map _ ≫ σ_D_amb) = _
    dsimp only [σ_D_amb]
    rw [show simplexEdge (1 : Fin 4).rev (0 : Fin 4).rev _ = simplexEdge (1 : Fin 3).succ (2 : Fin 3).succ _ from rfl,
      hE, ← Category.assoc, hEq, Category.assoc, sqDiagram_restrict_D]
    exact edgePosetDiagram_eq_opEdge (A := qcPoint.{u}) (B := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2))
  have hD_f12 : stdSimplex.map (simplexEdge (1 : Fin 4) 2 (by decide)) ≫ σ_D =
      catInfinityEdgeOf (C := qcArrow.{u}) (D := C_U) (SSet.yonedaEquiv.symm δ_U.edge) := by
    rw [opThreeSimplex_edge σ_D_amb 1 2 (by decide)]
    have hE := hTri_edgeR sqPosetInclTriD 0 1 (by decide)
    have hEq : stdSimplex.map (simplexEdge (0 : Fin 3) 1 (by decide)) ≫ sqPosetInclTriD = sqPosetInclDelta := by
      apply SSet.yonedaEquiv.injective; apply nerve.ext_of_isThin; funext i; fin_cases i <;> rfl
    change opOneSimplex (stdSimplex.map _ ≫ σ_D_amb) = _
    dsimp only [σ_D_amb]
    rw [show simplexEdge (2 : Fin 4).rev (1 : Fin 4).rev _ = simplexEdge (0 : Fin 3).succ (1 : Fin 3).succ _ from rfl,
      hE, ← Category.assoc, hEq, sqDiagram_restrict_Delta]
    exact edgePosetDiagram_eq_opEdge (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge)
  have hD_f13 : stdSimplex.map (simplexEdge (1 : Fin 4) 3 (by decide)) ≫ σ_D =
      catInfinityEdgeOf (C := qcArrow.{u}) (D := C_U) f_w0 := by
    rw [opThreeSimplex_edge σ_D_amb 1 3 (by decide)]
    have hE := hTri_edge0 sqPosetInclTriD 1
    have hPt : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) ≫
        sqPosetInclTriD = SSet.const (nerveEquiv.symm sqBotLeft.{u + 2}) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply nerve.ext_of_isThin; funext i; fin_cases i; rfl
    change opOneSimplex (stdSimplex.map _ ≫ σ_D_amb) = _
    dsimp only [σ_D_amb]
    rw [show simplexEdge (3 : Fin 4).rev (1 : Fin 4).rev _ = simplexEdge (0 : Fin 4) (1 : Fin 3).succ _ from rfl,
      hE, hPt, ← hResVtx sqBotLeft qcArrow.{u} hSqBotLeft, ← hw₀]
    have hEdgeW : overcategoryVertexEdgeMap ((pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)))).app
          (op ⦋0⦌) w₀) =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w₀)).val := by
      dsimp only [overcategoryVertexEdgeMap]; congr 1
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp]
      rfl
    rw [hEdgeW]
    exact opIso_edge_eq_catInfinityEdgeOf w₀
  have hD_f23 : stdSimplex.map (simplexEdge (2 : Fin 4) 3 (by decide)) ≫ σ_D = catInfinityEdgeOf (𝟙 C_U.1) := by
    rw [opThreeSimplex_edge σ_D_amb 2 3 (by decide)]
    have hE := hTri_edge0 sqPosetInclTriD 0
    have hPt : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) ≫
        sqPosetInclTriD = SSet.const (nerveEquiv.symm sqBot.{u + 2}) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply nerve.ext_of_isThin; funext i; fin_cases i; rfl
    change opOneSimplex (stdSimplex.map _ ≫ σ_D_amb) = _
    dsimp only [σ_D_amb]
    rw [show simplexEdge (3 : Fin 4).rev (2 : Fin 4).rev _ = simplexEdge (0 : Fin 4) (0 : Fin 3).succ _ from rfl,
      hE, hPt, ← hResVtx sqBot C_U hSqBot, hBot]
    exact opOneSimplex_const C_U
  have hD_δ3 : ∃ v, (twoSimplexHomEdge (stdSimplex.δ (3 : Fin 4) ≫ σ_D)).edge = (Edge.id v).edge := by
    rw [opThreeSimplex_face, show (3 : Fin 4).rev = 0 from rfl]; dsimp only [σ_D_amb]; rw [hTri_δ0]
    exact opTwoSimplex_ordinary_twoSimplexHomEdge_id (A := qcPoint.{u}) (B := C_U)
      (sqPosetInclTriD ≫ nerveMap (sqFunctor p_U U' δ_U)) rfl rfl
  obtain ⟨h_w0, uD, eD_raw, eDiagD, heD_raw, heDiagD, hEqD⟩ :=
    threeSimplex_evalPoint_natIso_of_id_δ3 σ_D hD_obj0 hD_obj1 hD_obj2 hD_obj3
      (stdSimplex.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm δ_U.edge) f_w0
      hD_f01 hD_f12 hD_f13 hD_f23 hD_δ3
  -- Compare `δ 1 ≫ σ_U = δ 1 ≫ σ_D`, `δ 2 ≫ σ_U = τ_U`, `δ 2 ≫ σ_D = τ_D`!
  have hFace_diag : stdSimplex.δ (1 : Fin 4) ≫ σ_U = stdSimplex.δ (1 : Fin 4) ≫ σ_D := by
    rw [opThreeSimplex_face, opThreeSimplex_face, show (1 : Fin 4).rev = (1 : Fin 3).succ from rfl]
    dsimp only [σ_U_amb, σ_D_amb]
    rw [hTri_δR sqPosetInclTriU 1, hTri_δR sqPosetInclTriD 1]
    have hEq : stdSimplex.δ (1 : Fin 3) ≫ sqPosetInclTriU = stdSimplex.δ (1 : Fin 3) ≫ sqPosetInclTriD := by
      apply SSet.yonedaEquiv.injective; apply nerve.ext_of_isThin; funext i; fin_cases i <;> rfl
    rw [hEq]
  have hFace_U : stdSimplex.δ (2 : Fin 4) ≫ σ_U = τ_U := by
    rw [opThreeSimplex_face, show (2 : Fin 4).rev = (0 : Fin 3).succ from rfl]
    dsimp only [σ_U_amb]; rw [hTri_δR sqPosetInclTriU 0]
    dsimp only [τ_U, x_U]
    have hEq : stdSimplex.δ (0 : Fin 3) ≫ sqPosetInclTriU = sqPosetInclU := by
      apply SSet.yonedaEquiv.injective; apply nerve.ext_of_isThin; funext i; fin_cases i <;> rfl
    rw [hEq, ← SSet.const_comp, simplicialOvercategoryHomEquiv_restrict]
  have hFace_D : stdSimplex.δ (2 : Fin 4) ≫ σ_D = τ_D := by
    rw [opThreeSimplex_face, show (2 : Fin 4).rev = (0 : Fin 3).succ from rfl]
    dsimp only [σ_D_amb]; rw [hTri_δR sqPosetInclTriD 0]
    dsimp only [τ_D, x_D]
    have hEq : stdSimplex.δ (0 : Fin 3) ≫ sqPosetInclTriD = sqPosetInclD := by
      apply SSet.yonedaEquiv.injective; apply nerve.ext_of_isThin; funext i; fin_cases i <;> rfl
    rw [hEq, ← SSet.const_comp, simplicialOvercategoryHomEquiv_restrict]
  have hEdgeEq {σ₁ σ₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hσ : σ₁ = σ₂)
      (ha1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 0) = qcPoint.{u})
      (hb1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 2) = C_U)
      (ha2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 0) = qcPoint.{u})
      (hb2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 2) = C_U) :
      (evalPointHom C_U).app (op ⦋1⦌) (twoSimplexHomEdge1 σ₁ ha1 hb1) =
        (evalPointHom C_U).app (op ⦋1⦌) (twoSimplexHomEdge1 σ₂ ha2 hb2) := by
    subst hσ; rfl
  have h0_U : (SSet.yonedaEquiv τ_U).obj (thickObj 2 0) = qcPoint.{u} := by
    rw [← hFace_U, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hU_obj0
  have h2_U : (SSet.yonedaEquiv τ_U).obj (thickObj 2 2) = C_U := by
    rw [← hFace_U, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hU_obj3
  have h0_D : (SSet.yonedaEquiv τ_D).obj (thickObj 2 0) = qcPoint.{u} := by
    rw [← hFace_D, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hD_obj0
  have h2_D : (SSet.yonedaEquiv τ_D).obj (thickObj 2 2) = C_U := by
    rw [← hFace_D, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hD_obj3
  have hDiagEdge : eDiagD.edge = eDiagU.edge :=
    heDiagD.trans ((hEdgeEq hFace_diag.symm _ _ _ _).trans heDiagU.symm)
  obtain rfl : uD = uU := by rw [← eDiagD.src_eq, hDiagEdge, eDiagU.src_eq]
  have hPt1 : (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      stdSimplex.obj₀Equiv.symm 1 := rfl
  have hPtU : (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ X_qc.1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      U' := by simp
  have hEUCast : ∀ {x y : X_qc.1 _⦋0⦌} (hxy : x = y)
      (eU : Edge uD ((L.map p_U).app (op ⦋0⦌) (ULift.up x)))
      (eDiag : Edge uD ((L.map p_U).app (op ⦋0⦌) (ULift.up x))),
      homMk eU ≫ θ_P.hom.app (HomotopyCategory.mk (ULift.up x)) = homMk eDiag →
      ∃ (eU' : Edge uD ((L.map p_U).app (op ⦋0⦌) (ULift.up y)))
        (eDiag' : Edge uD ((L.map p_U).app (op ⦋0⦌) (ULift.up y))),
        eU'.edge = eU.edge ∧ eDiag'.edge = eDiag.edge ∧
        homMk eU' ≫ θ_P.hom.app (HomotopyCategory.mk (ULift.up y)) = homMk eDiag' := by
    rintro _ _ rfl eU eDiag h; exact ⟨eU, eDiag, rfl, rfl, h⟩
  have hEDCast : ∀ {x y : qcArrow.{u}.1 _⦋0⦌} (hxy : x = y)
      (eD : Edge uD ((L.map f_w0).app (op ⦋0⦌) (ULift.up x)))
      (eDiag : Edge uD ((L.map (SSet.yonedaEquiv.symm δ_U.edge)).app (op ⦋0⦌) (ULift.up x))),
      homMk eD ≫ h_w0.hom.app (HomotopyCategory.mk (ULift.up x)) = homMk eDiag →
      ∃ (eD' : Edge uD ((L.map f_w0).app (op ⦋0⦌) (ULift.up y)))
        (eDiag' : Edge uD ((L.map (SSet.yonedaEquiv.symm δ_U.edge)).app (op ⦋0⦌) (ULift.up y))),
        eD'.edge = eD.edge ∧ eDiag'.edge = eDiag.edge ∧
        homMk eD' ≫ h_w0.hom.app (HomotopyCategory.mk (ULift.up y)) = homMk eDiag' := by
    rintro _ _ rfl eD eDiag h; exact ⟨eD, eDiag, rfl, rfl, h⟩
  obtain ⟨eU_fin, eDiagU_fin, heU_fin, heDiagU_fin, hEqU_fin⟩ := hEUCast hPtU eU_raw eDiagU hEqU
  obtain ⟨eD_fin, eDiagD_fin, heD_fin, heDiagD_fin, hEqD_fin⟩ := hEDCast hPt1 eD_raw eDiagD hEqD
  refine ⟨θ_P, h_w0, h0_U, h2_U, h0_D, h2_D, uD, eD_fin, eU_fin,
    heD_fin.trans (heD_raw.trans (hEdgeEq hFace_D _ _ h0_D h2_D)),
    heU_fin.trans (heU_raw.trans (hEdgeEq hFace_U _ _ h0_U h2_U)), ?_⟩
  rw [← Category.assoc, hEqD_fin, hEqU_fin]
  have hDiagHom : ∀ {a b₁ b₂ : (catInfinity.lift C_U) _⦋0⦌} (k₁ : Edge a b₁) (k₂ : Edge a b₂)
      (h : k₁.edge = k₂.edge) (hb : HomotopyCategory.mk b₁ = HomotopyCategory.mk b₂),
      homMk k₁ ≫ eqToHom hb = homMk k₂ := by
    rintro a b₁ b₂ k₁ k₂ h hb
    have hbb : b₁ = b₂ := by rw [← k₁.tgt_eq, h, k₂.tgt_eq]
    subst hbb
    rw [eqToHom_refl, Category.comp_id]
    exact congrArg homMk (Edge.ext h)
  exact hDiagHom eDiagD_fin eDiagU_fin
    ((heDiagD_fin.trans hDiagEdge).trans heDiagU_fin.symm) _

end SqPosetComparison

end

end HigherToposTheory.EtaleSliceFullFaithfulness
