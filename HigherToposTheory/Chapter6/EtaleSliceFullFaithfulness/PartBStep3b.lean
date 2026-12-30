module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3a

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory Limits
  HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 7b: 3-Simplex Square Commutation in `largeCatInfinity` -/

section ThreeSimplexSquare

private abbrev thickObj (n : ℕ) (k : Fin (n + 1)) :
    SimplicialThickening (ULift.{v} (Fin (n + 1))) :=
  SimplicialThickening.mk (ULift.up.{v} k)

private def thickPath {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) :
    thickObj.{v} n i ⟶ thickObj.{v} n j :=
  thickeningEndpointPath (ULift.up.{v} i) (ULift.up.{v} j) (by exact h)

private def thickPathLe {n : ℕ} {i j : Fin (n + 1)}
    {p q : thickObj.{v} n i ⟶ thickObj.{v} n j} (h : p.I ⊆ q.I) : p ⟶ q :=
  InducedCategory.homMk (homOfLE h)

private abbrev thickVert {n : ℕ} {i j : Fin (n + 1)}
    (p : thickObj.{v} n i ⟶ thickObj.{v} n j) :
    (nerve (thickObj.{v} n i ⟶ thickObj.{v} n j)) _⦋0⦌ :=
  ComposableArrows.mk₀ p

/-- Helper to prove equality of 1-simplices in the nerve of a path poset by checking their
left and right endpoints as subsets. -/
private theorem nervePath_ext₁ {n : ℕ} {i j : Fin (n + 1)}
    {a b : (nerve (thickObj.{v} n i ⟶ thickObj.{v} n j)) _⦋1⦌}
    (hL : (ComposableArrows.left a).I = (ComposableArrows.left b).I)
    (hR : (ComposableArrows.right a).I = (ComposableArrows.right b).I) : a = b :=
  ComposableArrows.ext₁ (SimplicialThickening.Path.ext hL) (SimplicialThickening.Path.ext hR) (by
    change InducedCategory.homMk _ = InducedCategory.homMk _
    rfl)

/-- Canonical 1-simplex in `nerve (thickObj 2 0 ⟶ thickObj 2 2)` from `{0, 2}` to `{0, 1, 2}`. -/
private def thickTriangleEdge :
    Edge (thickVert.{v} (thickPath.{v} (n := 2) 0 2 (by decide)))
      (thickVert.{v}
        (thickPath.{v} (n := 2) 0 1 (by decide) ≫ thickPath.{v} (n := 2) 1 2 (by decide))) :=
  let hle := thickPathLe.{v} (p := thickPath.{v} (n := 2) 0 2 (by decide))
    (q := thickPath.{v} (n := 2) 0 1 (by decide) ≫ thickPath.{v} (n := 2) 1 2 (by decide))
    (by
      intro x hx
      rcases Set.mem_insert_iff.1 hx with rfl | hx'
      · exact Or.inl (Set.mem_insert _ _)
      · rw [Set.mem_singleton_iff.1 hx']
        exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  Edge.mk (ComposableArrows.mk₁ hle)
    (by apply ComposableArrows.ext₀; rfl)
    (by apply ComposableArrows.ext₀; rfl)

/-- For any 2-simplex `τ : Δ[2] ⟶ largeCatInfinity`, its canonical 2-cell edge in
`(H.obj 0 ⟶[SSet] H.obj 2)` where `H = SSet.yonedaEquiv τ`. -/
private def twoSimplexHomEdge (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :=
  let H : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ catInfinitySimplicial.{u + 1} :=
    SSet.yonedaEquiv τ
  thickTriangleEdge.{u + 2}.map (H.map (thickObj 2 0) (thickObj 2 2))

/-- The underlying 1-simplex of `twoSimplexHomEdge τ`, transported along endpoint equalities
`h0` and `h2`. -/
private def twoSimplexHomEdge1 {A B : SmallQuasicategory.{u + 1}}
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (h0 : (SSet.yonedaEquiv τ).obj (thickObj 2 0) = A)
    (h2 : (SSet.yonedaEquiv τ).obj (thickObj 2 2) = B) :
    (A ⟶[SSet.{u + 2}] B) _⦋1⦌ :=
  (eqToHom (by rw [h0, h2]) :
    ((SSet.yonedaEquiv τ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
      (SSet.yonedaEquiv τ).obj (thickObj 2 2)) ⟶ (A ⟶[SSet.{u + 2}] B)).app (op ⦋1⦌)
    (twoSimplexHomEdge τ).edge

/-- Functoriality of `SSet.yonedaEquiv` on faces of a simplex in `simplicialNerveFunctor.obj B`. -/
private theorem yonedaEquiv_stdSimplex_map_comp_nerve {B : SmallSimplicialCategory.{v}}
    {m n : SimplexCategory} (f : m ⟶ n) (σ : stdSimplex.obj n ⟶ simplicialNerveFunctor.obj B) :
    SSet.yonedaEquiv (stdSimplex.map f ≫ σ) = cosimplicialThickening.map f ≫ SSet.yonedaEquiv σ :=
  (SSet.yonedaEquiv_naturality f σ).symm

/-- For any 3-simplex `σ : Δ[3] ⟶ largeCatInfinity`, the four 2-simplex faces `δ 2, δ 0, δ 1, δ 3`
form a commuting square in `HomotopyCategory (C₀ ⟶[SSet] C₃)`! -/
private theorem catInfinity_threeSimplex_square
    (σ : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :
    let G : cosimplicialThickening.{u + 2}.obj ⦋3⦌ ⟶ catInfinitySimplicial.{u + 1} :=
      SSet.yonedaEquiv σ
    let p01 := thickPath.{u + 2} (n := 3) 0 1 (by decide)
    let p12 := thickPath.{u + 2} (n := 3) 1 2 (by decide)
    let p23 := thickPath.{u + 2} (n := 3) 2 3 (by decide)
    let p02 := thickPath.{u + 2} (n := 3) 0 2 (by decide)
    let p13 := thickPath.{u + 2} (n := 3) 1 3 (by decide)
    let p03 := thickPath.{u + 2} (n := 3) 0 3 (by decide)
    let p013 := p01 ≫ p13
    let p023 := p02 ≫ p23
    let p0123 := p01 ≫ p12 ≫ p23
    let h03_013 : p03 ⟶ p013 := thickPathLe (by
      intro x hx
      rcases Set.mem_insert_iff.1 hx with rfl | hx'
      · exact Or.inl (Set.mem_insert _ _)
      · rw [Set.mem_singleton_iff.1 hx']
        exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    let h013_0123 : p013 ⟶ p0123 := thickPathLe (by
      intro x hx
      rcases hx with hx1 | hx2
      · exact Or.inl hx1
      · rcases Set.mem_insert_iff.1 hx2 with rfl | hx3
        · exact Or.inr (Or.inl (Set.mem_insert _ _))
        · rw [Set.mem_singleton_iff.1 hx3]
          exact Or.inr (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    let h03_023 : p03 ⟶ p023 := thickPathLe (by
      intro x hx
      rcases Set.mem_insert_iff.1 hx with rfl | hx'
      · exact Or.inl (Set.mem_insert _ _)
      · rw [Set.mem_singleton_iff.1 hx']
        exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    let h023_0123 : p023 ⟶ p0123 := thickPathLe (by
      intro x hx
      rcases hx with hx1 | hx2
      · rcases Set.mem_insert_iff.1 hx1 with rfl | hx3
        · exact Or.inl (Set.mem_insert _ _)
        · rw [Set.mem_singleton_iff.1 hx3]
          exact Or.inr (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · exact Or.inr (Or.inr hx2))
    let e03_013 : Edge (thickVert p03) (thickVert p013) :=
      Edge.mk (ComposableArrows.mk₁ h03_013) (by apply ComposableArrows.ext₀; rfl)
        (by apply ComposableArrows.ext₀; rfl)
    let e013_0123 : Edge (thickVert p013) (thickVert p0123) :=
      Edge.mk (ComposableArrows.mk₁ h013_0123) (by apply ComposableArrows.ext₀; rfl)
        (by apply ComposableArrows.ext₀; rfl)
    let e03_023 : Edge (thickVert p03) (thickVert p023) :=
      Edge.mk (ComposableArrows.mk₁ h03_023) (by apply ComposableArrows.ext₀; rfl)
        (by apply ComposableArrows.ext₀; rfl)
    let e023_0123 : Edge (thickVert p023) (thickVert p0123) :=
      Edge.mk (ComposableArrows.mk₁ h023_0123) (by apply ComposableArrows.ext₀; rfl)
        (by apply ComposableArrows.ext₀; rfl)
    homMk (e03_013.map (G.map (thickObj 3 0) (thickObj 3 3))) ≫
        homMk (e013_0123.map (G.map (thickObj 3 0) (thickObj 3 3))) =
      homMk (e03_023.map (G.map (thickObj 3 0) (thickObj 3 3))) ≫
        homMk (e023_0123.map (G.map (thickObj 3 0) (thickObj 3 3))) := by
  intro G p01 p12 p23 p02 p13 p03 p013 p023 p0123
    h03_013 h013_0123 h03_023 h023_0123 e03_013 e013_0123 e03_023 e023_0123
  let hDiag : p03 ⟶ p0123 := h03_013 ≫ h013_0123
  let eDiag : Edge (thickVert p03) (thickVert p0123) :=
    Edge.mk (ComposableArrows.mk₁ hDiag) (by apply ComposableArrows.ext₀; rfl)
      (by apply ComposableArrows.ext₀; rfl)
  let c1 : Edge.CompStruct e03_013 e013_0123 eDiag :=
    { simplex := ComposableArrows.mk₂ h03_013 h013_0123
      d₂ := by apply ComposableArrows.ext₁ <;> rfl
      d₀ := by apply ComposableArrows.ext₁ <;> rfl
      d₁ := by apply ComposableArrows.ext₁ <;> rfl }
  let c2 : Edge.CompStruct e03_023 e023_0123 eDiag :=
    { simplex := ComposableArrows.mk₂ h03_023 h023_0123
      d₂ := by apply ComposableArrows.ext₁ <;> rfl
      d₀ := by apply ComposableArrows.ext₁ <;> rfl
      d₁ := by apply ComposableArrows.ext₁ <;> rfl }
  let φ := G.map (thickObj 3 0) (thickObj 3 3)
  have h1 := HomotopyCategory.homMk_comp_homMk (c1.map φ)
  have h2 := HomotopyCategory.homMk_comp_homMk (c2.map φ)
  exact h1.trans h2.symm

/-- Canonical evaluation map `(qcPoint ⟶[SSet] D) ⟶ L.obj D` sending a 2-cell in
`catInfinitySimplicial` out of `qcPoint = Δ[0]` to an edge in `L.obj D`. -/
private def evalPointHom (D : SmallQuasicategory.{u + 1}) :
    (qcPoint.{u} ⟶[SSet.{u + 2}] D) ⟶ catInfinity.lift D :=
  catInfinity.homInclusion qcPoint.{u} D ≫
    evalAtVertex (show (catInfinity.lift qcPoint.{u}) _⦋0⦌ from
      ULift.up.{u + 2, u + 1} (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (catInfinity.lift D)

private theorem sset_associator_inv_fst (A B C : SSet.{v}) :
    (α_ A B C).inv ≫ fst (A ⊗ B) C = lift (fst A (B ⊗ C)) (snd A (B ⊗ C) ≫ fst B C) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b, c⟩; rfl

private theorem sset_associator_inv_snd (A B C : SSet.{v}) :
    (α_ A B C).inv ≫ snd (A ⊗ B) C = snd A (B ⊗ C) ≫ snd B C := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b, c⟩; rfl

private theorem sset_lift_rightUnitor_hom {T A : SSet.{v}} (f : T ⟶ A) (g : T ⟶ 𝟙_ SSet.{v}) :
    lift f g ≫ (ρ_ A).hom = f := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem evalPointHom_eComp_left {C₁ C₃ : SmallQuasicategory.{u + 1}}
    (f₀₁ : qcPoint.{u}.1 ⟶ C₁.1) :
    lift (SSet.const ((catInfinity.homVertexEquiv qcPoint.{u} C₁).symm f₀₁))
        (𝟙 (C₁ ⟶[SSet.{u + 2}] C₃)) ≫
      eComp SSet.{u + 2} qcPoint.{u} C₁ C₃ ≫ evalPointHom C₃ =
      catInfinity.homInclusion C₁ C₃ ≫
        evalAtVertex (show (catInfinity.lift C₁) _⦋0⦌ from
          ULift.up.{u + 2, u + 1} (f₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
          (catInfinity.lift C₃) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let H := (C₁ ⟶[SSet.{u + 2}] C₃)
  let pt0 : (catInfinity.lift qcPoint.{u}) _⦋0⦌ :=
    ULift.up.{u + 2, u + 1} (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  let pt1 : (catInfinity.lift C₁) _⦋0⦌ :=
    ULift.up.{u + 2, u + 1} (f₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  dsimp only [evalPointHom]
  rw [← Category.assoc (eComp _ _ _ _), catInfinity.eComp_homInclusion]
  rw [← Category.assoc, ← Category.assoc]
  rw [comp_evalAtVertex, comp_evalAtVertex]
  have h1 : (SSet.const ((catInfinity.homVertexEquiv qcPoint.{u} C₁).symm f₀₁) : H ⟶ _) ≫
      catInfinity.homInclusion qcPoint.{u} C₁ =
      isTerminalTensorUnit.from H ≫ curry' (L.map f₀₁) := by
    have hV : (SSet.const ((catInfinity.homVertexEquiv qcPoint.{u} C₁).symm f₀₁) : H ⟶ _) =
        isTerminalTensorUnit.from H ≫ catInfinity.homPointEquiv qcPoint.{u} C₁ f₀₁ := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      have h0 : (isTerminalTensorUnit.from H ≫ catInfinity.homPointEquiv qcPoint.{u} C₁ f₀₁).app d x =
          (catInfinity.homPointEquiv qcPoint.{u} C₁ f₀₁).app d PUnit.unit := rfl
      rw [h0]
      have hConst : ((catInfinity.homPointEquiv qcPoint.{u} C₁ f₀₁).app d PUnit.unit) =
          (qcPoint.{u} ⟶[SSet.{u + 2}] C₁).map ((Opposite.unop d).const ⦋0⦌ 0).op
            ((catInfinity.homPointEquiv qcPoint.{u} C₁ f₀₁).app (op ⦋0⦌) PUnit.unit) := by
        rw [← NatTrans.naturality_apply]; rfl
      rw [hConst]; rfl
    rw [hV, Category.assoc, catInfinity.homPointEquiv_homInclusion]
  rw [uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq]
  have hEv1 : lift (SSet.const pt0 : H ⟶ catInfinity.lift qcPoint.{u}) (𝟙 H) ≫
      (catInfinity.lift qcPoint.{u} ◁ (lift (SSet.const ((catInfinity.homVertexEquiv qcPoint.{u} C₁).symm f₀₁))
        (𝟙 H) ≫ (catInfinity.homInclusion qcPoint.{u} C₁ ⊗ₘ catInfinity.homInclusion C₁ C₃))) ≫
      (α_ _ _ _).inv ≫ ((ihom.ev (catInfinity.lift qcPoint.{u})).app (catInfinity.lift C₁) ▷ _) =
      lift (SSet.const pt1 : H ⟶ catInfinity.lift C₁) (catInfinity.homInclusion C₁ C₃) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, whiskerRight_fst,
        ← Category.assoc (α_ _ _ _).inv]
      dsimp only [Functor.comp_obj, tensorLeft, curriedTensor, Functor.id_obj]
      rw [sset_associator_inv_fst]
      have hP : lift (SSet.const pt0 : H ⟶ catInfinity.lift qcPoint.{u})
          (isTerminalTensorUnit.from H ≫ curry' (L.map f₀₁)) ≫
          (ihom.ev (catInfinity.lift qcPoint.{u})).app (catInfinity.lift C₁) = SSet.const pt1 := by
        have hSplit : lift (SSet.const pt0 : H ⟶ catInfinity.lift qcPoint.{u})
            (isTerminalTensorUnit.from H ≫ curry' (L.map f₀₁)) =
            lift (SSet.const pt0) (isTerminalTensorUnit.from H) ≫
              (catInfinity.lift qcPoint.{u} ◁ curry' (L.map f₀₁)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [hSplit, Category.assoc]
        have hEv : (catInfinity.lift qcPoint.{u} ◁ curry' (L.map f₀₁)) ≫
            (ihom.ev (catInfinity.lift qcPoint.{u})).app (catInfinity.lift C₁) =
            (ρ_ (catInfinity.lift qcPoint.{u})).hom ≫ L.map f₀₁ :=
          whiskerLeft_curry_ihom_ev_app _ _ _
        rw [hEv, ← Category.assoc, sset_lift_rightUnitor_hom, SSet.const_comp]; rfl
      rw [lift_fst, ← hP, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerLeft_fst, lift_fst]; exact (lift_fst _ _).symm
      · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc,
          lift_snd_assoc, Category.id_comp, tensorHom_fst, lift_fst_assoc, h1]
    · rw [Category.assoc, Category.assoc, Category.assoc, whiskerRight_snd]
      dsimp only [Functor.comp_obj, tensorLeft, curriedTensor, Functor.id_obj]
      rw [sset_associator_inv_snd, lift_snd]
      simp only [Category.assoc, whiskerLeft_snd_assoc, lift_snd_assoc, Category.id_comp,
        tensorHom_snd]
  have hAssoc : lift (SSet.const pt0 : H ⟶ catInfinity.lift qcPoint.{u}) (𝟙 H) ≫
      (catInfinity.lift qcPoint.{u} ◁ (lift (SSet.const ((catInfinity.homVertexEquiv qcPoint.{u} C₁).symm f₀₁))
        (𝟙 H) ≫ (catInfinity.homInclusion qcPoint.{u} C₁ ⊗ₘ catInfinity.homInclusion C₁ C₃))) ≫
      (α_ _ _ _).inv ≫ ((ihom.ev (catInfinity.lift qcPoint.{u})).app (catInfinity.lift C₁) ▷ _) ≫
      (ihom.ev (catInfinity.lift C₁)).app (catInfinity.lift C₃) =
      lift (SSet.const pt1 : H ⟶ catInfinity.lift C₁) (𝟙 H) ≫
        uncurry (catInfinity.homInclusion C₁ C₃) := by
    rw [reassoc_of% hEv1, ← uncurry_id_eq_ev]
    have hSplit : lift (SSet.const pt1 : H ⟶ catInfinity.lift C₁) (catInfinity.homInclusion C₁ C₃) =
        lift (SSet.const pt1 : H ⟶ catInfinity.lift C₁) (𝟙 H) ≫
          (catInfinity.lift C₁ ◁ catInfinity.homInclusion C₁ C₃) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hSplit, Category.assoc, ← uncurry_natural_left, Category.comp_id]
  simpa only [Category.assoc] using hAssoc

private theorem evalPointHom_eComp_right {C₂ C₃ : SmallQuasicategory.{u + 1}}
    (f₂₃ : C₂.1 ⟶ C₃.1) :
    lift (𝟙 (qcPoint.{u} ⟶[SSet.{u + 2}] C₂))
        (SSet.const ((catInfinity.homVertexEquiv C₂ C₃).symm f₂₃)) ≫
      eComp SSet.{u + 2} qcPoint.{u} C₂ C₃ ≫ evalPointHom C₃ =
      evalPointHom C₂ ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map f₂₃ := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let H := (qcPoint.{u} ⟶[SSet.{u + 2}] C₂)
  let pt0 : (catInfinity.lift qcPoint.{u}) _⦋0⦌ :=
    ULift.up.{u + 2, u + 1} (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  dsimp only [evalPointHom]
  rw [← Category.assoc (eComp _ _ _ _), catInfinity.eComp_homInclusion]
  rw [← Category.assoc, ← Category.assoc]
  rw [comp_evalAtVertex, comp_evalAtVertex]
  have h2 : (SSet.const ((catInfinity.homVertexEquiv C₂ C₃).symm f₂₃) : H ⟶ _) ≫
      catInfinity.homInclusion C₂ C₃ =
      isTerminalTensorUnit.from H ≫ curry' (L.map f₂₃) := by
    have hV : (SSet.const ((catInfinity.homVertexEquiv C₂ C₃).symm f₂₃) : H ⟶ _) =
        isTerminalTensorUnit.from H ≫ catInfinity.homPointEquiv C₂ C₃ f₂₃ := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      have h0 : (isTerminalTensorUnit.from H ≫ catInfinity.homPointEquiv C₂ C₃ f₂₃).app d x =
          (catInfinity.homPointEquiv C₂ C₃ f₂₃).app d PUnit.unit := rfl
      rw [h0]
      have hConst : ((catInfinity.homPointEquiv C₂ C₃ f₂₃).app d PUnit.unit) =
          (C₂ ⟶[SSet.{u + 2}] C₃).map ((Opposite.unop d).const ⦋0⦌ 0).op
            ((catInfinity.homPointEquiv C₂ C₃ f₂₃).app (op ⦋0⦌) PUnit.unit) := by
        rw [← NatTrans.naturality_apply]; rfl
      rw [hConst]; rfl
    rw [hV, Category.assoc, catInfinity.homPointEquiv_homInclusion]
  rw [uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq]
  have hEv1 : lift (SSet.const pt0 : H ⟶ catInfinity.lift qcPoint.{u}) (𝟙 H) ≫
      (catInfinity.lift qcPoint.{u} ◁ (lift (𝟙 H)
        (SSet.const ((catInfinity.homVertexEquiv C₂ C₃).symm f₂₃)) ≫
        (catInfinity.homInclusion qcPoint.{u} C₂ ⊗ₘ catInfinity.homInclusion C₂ C₃))) ≫
      (α_ _ _ _).inv ≫ ((ihom.ev (catInfinity.lift qcPoint.{u})).app (catInfinity.lift C₂) ▷ _) =
      lift (lift (SSet.const pt0 : H ⟶ catInfinity.lift qcPoint.{u}) (𝟙 H) ≫
        uncurry (catInfinity.homInclusion qcPoint.{u} C₂)) (isTerminalTensorUnit.from H ≫ curry' (L.map f₂₃)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, whiskerRight_fst,
        ← Category.assoc (α_ _ _ _).inv]
      dsimp only [Functor.comp_obj, tensorLeft, curriedTensor, Functor.id_obj]
      rw [sset_associator_inv_fst, lift_fst,
        ← uncurry_id_eq_ev, ← Category.assoc, ← Category.assoc]
      have hSplit : lift (SSet.const pt0 : H ⟶ catInfinity.lift qcPoint.{u}) (𝟙 H) ≫
          (catInfinity.lift qcPoint.{u} ◁ (lift (𝟙 H)
            (SSet.const ((catInfinity.homVertexEquiv C₂ C₃).symm f₂₃)) ≫
            (catInfinity.homInclusion qcPoint.{u} C₂ ⊗ₘ catInfinity.homInclusion C₂ C₃))) ≫
          lift (fst _ _) (snd _ _ ≫ fst _ _) =
          lift (SSet.const pt0 : H ⟶ catInfinity.lift qcPoint.{u}) (𝟙 H) ≫
            (catInfinity.lift qcPoint.{u} ◁ catInfinity.homInclusion qcPoint.{u} C₂) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
        · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, whiskerLeft_snd,
            lift_snd_assoc, Category.id_comp, tensorHom_fst, lift_fst_assoc]
      rw [Category.assoc, Category.assoc, reassoc_of% hSplit, ← uncurry_natural_left, Category.comp_id]
    · rw [Category.assoc, Category.assoc, Category.assoc, whiskerRight_snd]
      dsimp only [Functor.comp_obj, tensorLeft, curriedTensor, Functor.id_obj]
      rw [sset_associator_inv_snd, lift_snd]
      simp only [Category.assoc, whiskerLeft_snd_assoc, lift_snd_assoc, Category.id_comp,
        tensorHom_snd, h2]
  have hAssoc : lift (SSet.const pt0 : H ⟶ catInfinity.lift qcPoint.{u}) (𝟙 H) ≫
      (catInfinity.lift qcPoint.{u} ◁ (lift (𝟙 H)
        (SSet.const ((catInfinity.homVertexEquiv C₂ C₃).symm f₂₃)) ≫
        (catInfinity.homInclusion qcPoint.{u} C₂ ⊗ₘ catInfinity.homInclusion C₂ C₃))) ≫
      (α_ _ _ _).inv ≫ ((ihom.ev (catInfinity.lift qcPoint.{u})).app (catInfinity.lift C₂) ▷ _) ≫
      (ihom.ev (catInfinity.lift C₂)).app (catInfinity.lift C₃) =
      (lift (SSet.const pt0 : H ⟶ catInfinity.lift qcPoint.{u}) (𝟙 H) ≫
        uncurry (catInfinity.homInclusion qcPoint.{u} C₂)) ≫ L.map f₂₃ := by
    rw [reassoc_of% hEv1]
    have hSplit : lift (lift (SSet.const pt0 : H ⟶ catInfinity.lift qcPoint.{u}) (𝟙 H) ≫
        uncurry (catInfinity.homInclusion qcPoint.{u} C₂)) (isTerminalTensorUnit.from H ≫ curry' (L.map f₂₃)) =
        lift (lift (SSet.const pt0 : H ⟶ catInfinity.lift qcPoint.{u}) (𝟙 H) ≫
          uncurry (catInfinity.homInclusion qcPoint.{u} C₂)) (isTerminalTensorUnit.from H) ≫
          (catInfinity.lift C₂ ◁ curry' (L.map f₂₃)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hSplit, Category.assoc]
    have hEv : (catInfinity.lift C₂ ◁ curry' (L.map f₂₃)) ≫
        (ihom.ev (catInfinity.lift C₂)).app (catInfinity.lift C₃) =
        (ρ_ (catInfinity.lift C₂)).hom ≫ L.map f₂₃ :=
      whiskerLeft_curry_ihom_ev_app _ _ _
    rw [hEv, ← Category.assoc, sset_lift_rightUnitor_hom]
  simpa only [Category.assoc] using hAssoc

private theorem twoSimplexHomEdge_of_σ_zero
    (e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :
    let H : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ catInfinitySimplicial.{u + 1} :=
      SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 2) ≫ e)
    (twoSimplexHomEdge (stdSimplex.σ (0 : Fin 2) ≫ e)).edge =
      (Edge.id ((H.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
  intro H
  let E : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ catInfinitySimplicial.{u + 1} :=
    SSet.yonedaEquiv e
  have hH : H = cosimplicialThickening.map (SimplexCategory.σ (0 : Fin 2)) ≫ E :=
    yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.σ (0 : Fin 2)) e
  have hDeg : ((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 2))).map
      (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.edge =
      (Edge.id (((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 2))).map
        (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
    apply nervePath_ext₁
    · rfl
    · ext ⟨t⟩; fin_cases t
      · constructor
        · intro _; exact ⟨⟨0⟩, Or.inl rfl, rfl⟩
        · intro _; exact ⟨⟨0⟩, Or.inl (Or.inl rfl), rfl⟩
      · constructor
        · rintro ⟨⟨k⟩, hk, hEq⟩
          fin_cases k
          · cases hEq
          · cases hEq
          · exact ⟨⟨2⟩, Or.inr rfl, hEq⟩
        · intro _; exact ⟨⟨2⟩, Or.inr (Or.inr rfl), rfl⟩
  have hMap : ∀ {G₁ G₂ : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ catInfinitySimplicial.{u + 1}}
      (h : G₁ = G₂),
      (thickTriangleEdge.map (G₁.map (thickObj 2 0) (thickObj 2 2))).edge =
        (Edge.id ((G₁.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge →
      (thickTriangleEdge.map (G₂.map (thickObj 2 0) (thickObj 2 2))).edge =
        (Edge.id ((G₂.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
    rintro _ _ rfl h; exact h
  refine hMap hH.symm ?_
  change (E.map _ _).app (op ⦋1⦌)
      (((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 2))).map
        (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.edge) = _
  rw [hDeg]
  exact congrArg Edge.edge (Edge.map_id _ _)

private theorem twoSimplexHomEdge_of_σ_one
    (e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :
    let H : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ catInfinitySimplicial.{u + 1} :=
      SSet.yonedaEquiv (stdSimplex.σ (1 : Fin 2) ≫ e)
    (twoSimplexHomEdge (stdSimplex.σ (1 : Fin 2) ≫ e)).edge =
      (Edge.id ((H.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
  intro H
  let E : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ catInfinitySimplicial.{u + 1} :=
    SSet.yonedaEquiv e
  have hH : H = cosimplicialThickening.map (SimplexCategory.σ (1 : Fin 2)) ≫ E :=
    yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.σ (1 : Fin 2)) e
  have hDeg : ((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (1 : Fin 2))).map
      (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.edge =
      (Edge.id (((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (1 : Fin 2))).map
        (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
    apply nervePath_ext₁
    · rfl
    · ext ⟨t⟩; fin_cases t
      · constructor
        · intro _; exact ⟨⟨0⟩, Or.inl rfl, rfl⟩
        · intro _; exact ⟨⟨0⟩, Or.inl (Or.inl rfl), rfl⟩
      · constructor
        · intro _; exact ⟨⟨2⟩, Or.inr rfl, rfl⟩
        · intro _; exact ⟨⟨2⟩, Or.inr (Or.inr rfl), rfl⟩
  have hMap : ∀ {G₁ G₂ : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ catInfinitySimplicial.{u + 1}}
      (h : G₁ = G₂),
      (thickTriangleEdge.map (G₁.map (thickObj 2 0) (thickObj 2 2))).edge =
        (Edge.id ((G₁.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge →
      (thickTriangleEdge.map (G₂.map (thickObj 2 0) (thickObj 2 2))).edge =
        (Edge.id ((G₂.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
    rintro _ _ rfl h; exact h
  refine hMap hH.symm ?_
  change (E.map _ _).app (op ⦋1⦌)
      (((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (1 : Fin 2))).map
        (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.edge) = _
  rw [hDeg]
  exact congrArg Edge.edge (Edge.map_id _ _)

private theorem thickFace_δ2 :
    ((cosimplicialThickening.{u + 2}.map (SimplexCategory.δ (2 : Fin 4))).map
      (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.edge =
      ComposableArrows.mk₁ (thickPathLe (p := thickPath.{u + 2} (n := 3) 0 3 (by decide))
        (q := thickPath.{u + 2} (n := 3) 0 1 (by decide) ≫ thickPath.{u + 2} (n := 3) 1 3 (by decide))
        (by
          intro x hx; rcases Set.mem_insert_iff.1 hx with rfl | hx'
          · exact Or.inl (Set.mem_insert _ _)
          · rw [Set.mem_singleton_iff.1 hx']; exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) := by
  apply nervePath_ext₁
  · ext ⟨t⟩; constructor
    · rintro ⟨⟨k⟩, (hk | hk), hEq⟩
      · cases hk; exact Or.inl hEq.symm
      · cases Set.mem_singleton_iff.1 hk; exact Or.inr hEq.symm
    · rintro (ht | ht)
      · cases ht; exact ⟨⟨0⟩, Or.inl rfl, rfl⟩
      · cases Set.mem_singleton_iff.1 ht; exact ⟨⟨2⟩, Or.inr rfl, rfl⟩
  · ext ⟨t⟩; constructor
    · rintro ⟨⟨k⟩, (hk | hk) | (hk | hk), hEq⟩
      · cases hk; exact Or.inl (Or.inl hEq.symm)
      · cases Set.mem_singleton_iff.1 hk; exact Or.inl (Or.inr hEq.symm)
      · cases hk; exact Or.inr (Or.inl hEq.symm)
      · cases Set.mem_singleton_iff.1 hk; exact Or.inr (Or.inr hEq.symm)
    · rintro ((ht | ht) | (ht | ht))
      · cases ht; exact ⟨⟨0⟩, Or.inl (Or.inl rfl), rfl⟩
      · cases Set.mem_singleton_iff.1 ht; exact ⟨⟨1⟩, Or.inl (Or.inr rfl), rfl⟩
      · cases ht; exact ⟨⟨1⟩, Or.inr (Or.inl rfl), rfl⟩
      · cases Set.mem_singleton_iff.1 ht; exact ⟨⟨2⟩, Or.inr (Or.inr rfl), rfl⟩

private theorem thickFace_δ1 :
    ((cosimplicialThickening.{u + 2}.map (SimplexCategory.δ (1 : Fin 4))).map
      (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.edge =
      ComposableArrows.mk₁ (thickPathLe (p := thickPath.{u + 2} (n := 3) 0 3 (by decide))
        (q := thickPath.{u + 2} (n := 3) 0 2 (by decide) ≫ thickPath.{u + 2} (n := 3) 2 3 (by decide))
        (by
          intro x hx; rcases Set.mem_insert_iff.1 hx with rfl | hx'
          · exact Or.inl (Set.mem_insert _ _)
          · rw [Set.mem_singleton_iff.1 hx']; exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) := by
  apply nervePath_ext₁
  · ext ⟨t⟩; constructor
    · rintro ⟨⟨k⟩, (hk | hk), hEq⟩
      · cases hk; exact Or.inl hEq.symm
      · cases Set.mem_singleton_iff.1 hk; exact Or.inr hEq.symm
    · rintro (ht | ht)
      · cases ht; exact ⟨⟨0⟩, Or.inl rfl, rfl⟩
      · cases Set.mem_singleton_iff.1 ht; exact ⟨⟨2⟩, Or.inr rfl, rfl⟩
  · ext ⟨t⟩; constructor
    · rintro ⟨⟨k⟩, (hk | hk) | (hk | hk), hEq⟩
      · cases hk; exact Or.inl (Or.inl hEq.symm)
      · cases Set.mem_singleton_iff.1 hk; exact Or.inl (Or.inr hEq.symm)
      · cases hk; exact Or.inr (Or.inl hEq.symm)
      · cases Set.mem_singleton_iff.1 hk; exact Or.inr (Or.inr hEq.symm)
    · rintro ((ht | ht) | (ht | ht))
      · cases ht; exact ⟨⟨0⟩, Or.inl (Or.inl rfl), rfl⟩
      · cases Set.mem_singleton_iff.1 ht; exact ⟨⟨1⟩, Or.inl (Or.inr rfl), rfl⟩
      · cases ht; exact ⟨⟨1⟩, Or.inr (Or.inl rfl), rfl⟩
      · cases Set.mem_singleton_iff.1 ht; exact ⟨⟨2⟩, Or.inr (Or.inr rfl), rfl⟩

private theorem thickFace_δ0 :
    (lift (SSet.const (thickVert (thickPath.{u + 2} (n := 3) 0 1 (by decide)))) (𝟙 _) ≫
        eComp SSet.{u + 2} (thickObj 3 0) (thickObj 3 1) (thickObj 3 3)).app (op ⦋1⦌)
      (((cosimplicialThickening.{u + 2}.map (SimplexCategory.δ (0 : Fin 4))).map
        (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.edge) =
      ComposableArrows.mk₁ (thickPathLe
        (p := thickPath.{u + 2} (n := 3) 0 1 (by decide) ≫ thickPath.{u + 2} (n := 3) 1 3 (by decide))
        (q := thickPath.{u + 2} (n := 3) 0 1 (by decide) ≫
          thickPath.{u + 2} (n := 3) 1 2 (by decide) ≫ thickPath.{u + 2} (n := 3) 2 3 (by decide))
        (by
          intro x hx; rcases hx with hx1 | hx2
          · exact Or.inl hx1
          · rcases Set.mem_insert_iff.1 hx2 with rfl | hx3
            · exact Or.inr (Or.inl (Set.mem_insert _ _))
            · rw [Set.mem_singleton_iff.1 hx3]
              exact Or.inr (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))))) := by
  apply nervePath_ext₁
  · ext ⟨t⟩; constructor
    · rintro (ht | ⟨⟨k⟩, (hk | hk), hEq⟩)
      · exact Or.inl ht
      · cases hk; exact Or.inr (Or.inl hEq.symm)
      · cases Set.mem_singleton_iff.1 hk; exact Or.inr (Or.inr hEq.symm)
    · rintro (ht | (ht | ht))
      · exact Or.inl ht
      · cases ht; exact Or.inr ⟨⟨0⟩, Or.inl rfl, rfl⟩
      · cases Set.mem_singleton_iff.1 ht; exact Or.inr ⟨⟨2⟩, Or.inr rfl, rfl⟩
  · ext ⟨t⟩; constructor
    · rintro (ht | ⟨⟨k⟩, (hk | hk) | (hk | hk), hEq⟩)
      · exact Or.inl ht
      · cases hk; exact Or.inr (Or.inl (Or.inl hEq.symm))
      · cases Set.mem_singleton_iff.1 hk; exact Or.inr (Or.inl (Or.inr hEq.symm))
      · cases hk; exact Or.inr (Or.inr (Or.inl hEq.symm))
      · cases Set.mem_singleton_iff.1 hk; exact Or.inr (Or.inr (Or.inr hEq.symm))
    · rintro (ht | (ht | ht) | (ht | ht))
      · exact Or.inl ht
      · cases ht; exact Or.inr ⟨⟨0⟩, Or.inl (Or.inl rfl), rfl⟩
      · cases Set.mem_singleton_iff.1 ht; exact Or.inr ⟨⟨1⟩, Or.inl (Or.inr rfl), rfl⟩
      · cases ht; exact Or.inr ⟨⟨1⟩, Or.inr (Or.inl rfl), rfl⟩
      · cases Set.mem_singleton_iff.1 ht; exact Or.inr ⟨⟨2⟩, Or.inr (Or.inr rfl), rfl⟩

private theorem thickFace_δ3 :
    (lift (𝟙 _) (SSet.const (thickVert (thickPath.{u + 2} (n := 3) 2 3 (by decide)))) ≫
        eComp SSet.{u + 2} (thickObj 3 0) (thickObj 3 2) (thickObj 3 3)).app (op ⦋1⦌)
      (((cosimplicialThickening.{u + 2}.map (SimplexCategory.δ (3 : Fin 4))).map
        (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.edge) =
      ComposableArrows.mk₁ (thickPathLe
        (p := thickPath.{u + 2} (n := 3) 0 2 (by decide) ≫ thickPath.{u + 2} (n := 3) 2 3 (by decide))
        (q := thickPath.{u + 2} (n := 3) 0 1 (by decide) ≫
          thickPath.{u + 2} (n := 3) 1 2 (by decide) ≫ thickPath.{u + 2} (n := 3) 2 3 (by decide))
        (by
          intro x hx; rcases hx with hx1 | hx2
          · rcases Set.mem_insert_iff.1 hx1 with rfl | hx3
            · exact Or.inl (Set.mem_insert _ _)
            · rw [Set.mem_singleton_iff.1 hx3]
              exact Or.inr (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          · exact Or.inr (Or.inr hx2))) := by
  apply nervePath_ext₁
  · ext ⟨t⟩; constructor
    · rintro (⟨⟨k⟩, (hk | hk), hEq⟩ | ht)
      · cases hk; exact Or.inl (Or.inl hEq.symm)
      · cases Set.mem_singleton_iff.1 hk; exact Or.inl (Or.inr hEq.symm)
      · exact Or.inr ht
    · rintro ((ht | ht) | ht)
      · cases ht; exact Or.inl ⟨⟨0⟩, Or.inl rfl, rfl⟩
      · cases Set.mem_singleton_iff.1 ht; exact Or.inl ⟨⟨2⟩, Or.inr rfl, rfl⟩
      · exact Or.inr ht
  · ext ⟨t⟩; constructor
    · rintro (⟨⟨k⟩, (hk | hk) | (hk | hk), hEq⟩ | ht)
      · cases hk; exact Or.inl (Or.inl hEq.symm)
      · cases Set.mem_singleton_iff.1 hk; exact Or.inl (Or.inr hEq.symm)
      · cases hk; exact Or.inr (Or.inl (Or.inl hEq.symm))
      · cases Set.mem_singleton_iff.1 hk; exact Or.inr (Or.inl (Or.inr hEq.symm))
      · exact Or.inr (Or.inr ht)
    · rintro ((ht | ht) | (ht | ht) | ht)
      · cases ht; exact Or.inl ⟨⟨0⟩, Or.inl (Or.inl rfl), rfl⟩
      · cases Set.mem_singleton_iff.1 ht; exact Or.inl ⟨⟨1⟩, Or.inl (Or.inr rfl), rfl⟩
      · cases ht; exact Or.inl ⟨⟨1⟩, Or.inr (Or.inl rfl), rfl⟩
      · cases Set.mem_singleton_iff.1 ht; exact Or.inl ⟨⟨2⟩, Or.inr (Or.inr rfl), rfl⟩
      · exact Or.inr ht

set_option maxHeartbeats 600000 in
/-- Given a 3-simplex `σ : Δ[3] ⟶ largeCatInfinity`, relates the four edges of
`catInfinity_threeSimplex_square σ` to `twoSimplexHomEdge1` of the four 2-simplex faces of `σ`. -/
private theorem catInfinity_threeSimplex_square_faces
    (σ : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :
    let G : cosimplicialThickening.{u + 2}.obj ⦋3⦌ ⟶ catInfinitySimplicial.{u + 1} :=
      SSet.yonedaEquiv σ
    let C₀ : SmallQuasicategory.{u + 1} := G.obj (thickObj 3 0)
    let C₁ : SmallQuasicategory.{u + 1} := G.obj (thickObj 3 1)
    let C₂ : SmallQuasicategory.{u + 1} := G.obj (thickObj 3 2)
    let C₃ : SmallQuasicategory.{u + 1} := G.obj (thickObj 3 3)
    let p01 := thickPath.{u + 2} (n := 3) 0 1 (by decide)
    let p23 := thickPath.{u + 2} (n := 3) 2 3 (by decide)
    let f01_v : (C₀ ⟶[SSet.{u + 2}] C₁) _⦋0⦌ :=
      (G.map (thickObj 3 0) (thickObj 3 1)).app (op ⦋0⦌) (thickVert p01)
    let f23_v : (C₂ ⟶[SSet.{u + 2}] C₃) _⦋0⦌ :=
      (G.map (thickObj 3 2) (thickObj 3 3)).app (op ⦋0⦌) (thickVert p23)
    have hFace (k : Fin 4) :
        SSet.yonedaEquiv (stdSimplex.δ k ≫ σ) = cosimplicialThickening.map (SimplexCategory.δ k) ≫ G :=
      yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.δ k) σ
    let e₂ : (C₀ ⟶[SSet.{u + 2}] C₃) _⦋1⦌ :=
      twoSimplexHomEdge1 (stdSimplex.δ (2 : Fin 4) ≫ σ)
        (by rw [hFace 2]; rfl) (by rw [hFace 2]; rfl)
    let e₀ : (C₀ ⟶[SSet.{u + 2}] C₃) _⦋1⦌ :=
      (lift (SSet.const f01_v) (𝟙 _) ≫ eComp SSet.{u + 2} C₀ C₁ C₃).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (stdSimplex.δ (0 : Fin 4) ≫ σ)
          (by rw [hFace 0]; rfl) (by rw [hFace 0]; rfl))
    let e₁ : (C₀ ⟶[SSet.{u + 2}] C₃) _⦋1⦌ :=
      twoSimplexHomEdge1 (stdSimplex.δ (1 : Fin 4) ≫ σ)
        (by rw [hFace 1]; rfl) (by rw [hFace 1]; rfl)
    let e₃ : (C₀ ⟶[SSet.{u + 2}] C₃) _⦋1⦌ :=
      (lift (𝟙 _) (SSet.const f23_v) ≫ eComp SSet.{u + 2} C₀ C₂ C₃).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (stdSimplex.δ (3 : Fin 4) ≫ σ)
          (by rw [hFace 3]; rfl) (by rw [hFace 3]; rfl))
    ∃ (he₂ : Edge ((C₀ ⟶[SSet.{u + 2}] C₃).δ (1 : Fin 2) e₂) ((C₀ ⟶[SSet.{u + 2}] C₃).δ (0 : Fin 2) e₂))
      (he₀ : Edge ((C₀ ⟶[SSet.{u + 2}] C₃).δ (0 : Fin 2) e₂) ((C₀ ⟶[SSet.{u + 2}] C₃).δ (0 : Fin 2) e₀))
      (he₁ : Edge ((C₀ ⟶[SSet.{u + 2}] C₃).δ (1 : Fin 2) e₂) ((C₀ ⟶[SSet.{u + 2}] C₃).δ (0 : Fin 2) e₁))
      (he₃ : Edge ((C₀ ⟶[SSet.{u + 2}] C₃).δ (0 : Fin 2) e₁) ((C₀ ⟶[SSet.{u + 2}] C₃).δ (0 : Fin 2) e₀)),
      he₂.edge = e₂ ∧ he₀.edge = e₀ ∧ he₁.edge = e₁ ∧ he₃.edge = e₃ ∧
      homMk he₂ ≫ homMk he₀ = homMk he₁ ≫ homMk he₃ := by
  intro G C₀ C₁ C₂ C₃ p01 p23 f01_v f23_v hFace e₂ e₀ e₁ e₃
  let p12 := thickPath.{u + 2} (n := 3) 1 2 (by decide)
  let p02 := thickPath.{u + 2} (n := 3) 0 2 (by decide)
  let p13 := thickPath.{u + 2} (n := 3) 1 3 (by decide)
  let p03 := thickPath.{u + 2} (n := 3) 0 3 (by decide)
  let p013 := p01 ≫ p13
  let p023 := p02 ≫ p23
  let p0123 := p01 ≫ p12 ≫ p23
  let h03_013 : p03 ⟶ p013 := thickPathLe (by
    intro x hx
    rcases Set.mem_insert_iff.1 hx with rfl | hx'
    · exact Or.inl (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.1 hx']
      exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let h013_0123 : p013 ⟶ p0123 := thickPathLe (by
    intro x hx
    rcases hx with hx1 | hx2
    · exact Or.inl hx1
    · rcases Set.mem_insert_iff.1 hx2 with rfl | hx3
      · exact Or.inr (Or.inl (Set.mem_insert _ _))
      · rw [Set.mem_singleton_iff.1 hx3]
        exact Or.inr (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  let h03_023 : p03 ⟶ p023 := thickPathLe (by
    intro x hx
    rcases Set.mem_insert_iff.1 hx with rfl | hx'
    · exact Or.inl (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.1 hx']
      exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let h023_0123 : p023 ⟶ p0123 := thickPathLe (by
    intro x hx
    rcases hx with hx1 | hx2
    · rcases Set.mem_insert_iff.1 hx1 with rfl | hx3
      · exact Or.inl (Set.mem_insert _ _)
      · rw [Set.mem_singleton_iff.1 hx3]
        exact Or.inr (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · exact Or.inr (Or.inr hx2))
  let e03_013 : Edge (thickVert p03) (thickVert p013) :=
    Edge.mk (ComposableArrows.mk₁ h03_013) (by apply ComposableArrows.ext₀; rfl)
      (by apply ComposableArrows.ext₀; rfl)
  let e013_0123 : Edge (thickVert p013) (thickVert p0123) :=
    Edge.mk (ComposableArrows.mk₁ h013_0123) (by apply ComposableArrows.ext₀; rfl)
      (by apply ComposableArrows.ext₀; rfl)
  let e03_023 : Edge (thickVert p03) (thickVert p023) :=
    Edge.mk (ComposableArrows.mk₁ h03_023) (by apply ComposableArrows.ext₀; rfl)
      (by apply ComposableArrows.ext₀; rfl)
  let e023_0123 : Edge (thickVert p023) (thickVert p0123) :=
    Edge.mk (ComposableArrows.mk₁ h023_0123) (by apply ComposableArrows.ext₀; rfl)
      (by apply ComposableArrows.ext₀; rfl)
  let φ := G.map (thickObj 3 0) (thickObj 3 3)
  let E₂ := e03_013.map φ
  let E₀ := e013_0123.map φ
  let E₁ := e03_023.map φ
  let E₃ := e023_0123.map φ
  have hSq : homMk E₂ ≫ homMk E₀ = homMk E₁ ≫ homMk E₃ :=
    catInfinity_threeSimplex_square σ
  have hTrans {A B : SmallQuasicategory.{u + 1}}
      {H₁ H₂ : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ catInfinitySimplicial.{u + 1}}
      (h : H₁ = H₂) (h0 : H₁.obj (thickObj 2 0) = A) (h2 : H₁.obj (thickObj 2 2) = B) :
      (eqToHom (by rw [h0, h2]) : (H₁.obj (thickObj 2 0) ⟶[SSet.{u + 2}] H₁.obj (thickObj 2 2)) ⟶
        (A ⟶[SSet.{u + 2}] B)).app (op ⦋1⦌)
        ((H₁.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.edge) =
      (eqToHom (by rw [← h, h0, h2]) : (H₂.obj (thickObj 2 0) ⟶[SSet.{u + 2}] H₂.obj (thickObj 2 2)) ⟶
        (A ⟶[SSet.{u + 2}] B)).app (op ⦋1⦌)
        ((H₂.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.edge) := by
    subst h; rfl
  have hF2 : E₂.edge = e₂ := by
    change φ.app (op ⦋1⦌) (ComposableArrows.mk₁ _) = _
    rw [← thickFace_δ2.{u}]
    exact hTrans (hFace 2).symm rfl rfl
  have hF1 : E₁.edge = e₁ := by
    change φ.app (op ⦋1⦌) (ComposableArrows.mk₁ _) = _
    rw [← thickFace_δ1.{u}]
    exact hTrans (hFace 1).symm rfl rfl
  have hF0 : E₀.edge = e₀ := by
    have hCompNat : lift (SSet.const (thickVert p01)) (𝟙 _) ≫
        eComp SSet.{u + 2} (thickObj 3 0) (thickObj 3 1) (thickObj 3 3) ≫ φ =
        G.map (thickObj 3 1) (thickObj 3 3) ≫
          lift (SSet.const f01_v) (𝟙 _) ≫ eComp SSet.{u + 2} C₀ C₁ C₃ := by
      rw [G.map_comp (thickObj 3 0) (thickObj 3 1) (thickObj 3 3), ← Category.assoc,
        ← Category.assoc (G.map _ _)]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, Category.assoc, lift_fst,
          SSet.comp_const, SSet.const_comp]
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    change φ.app (op ⦋1⦌) (ComposableArrows.mk₁ _) = _
    rw [← thickFace_δ0.{u}]
    have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hCompNat (op ⦋1⦌))
      (((cosimplicialThickening.{u + 2}.map (SimplexCategory.δ (0 : Fin 4))).map
        (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.edge)
    exact hApp.trans (congrArg ((lift (SSet.const f01_v) (𝟙 _) ≫ eComp SSet.{u + 2} C₀ C₁ C₃).app (op ⦋1⦌))
      (hTrans (hFace 0).symm rfl rfl))
  have hF3 : E₃.edge = e₃ := by
    have hCompNat : lift (𝟙 _) (SSet.const (thickVert p23)) ≫
        eComp SSet.{u + 2} (thickObj 3 0) (thickObj 3 2) (thickObj 3 3) ≫ φ =
        G.map (thickObj 3 0) (thickObj 3 2) ≫
          lift (𝟙 _) (SSet.const f23_v) ≫ eComp SSet.{u + 2} C₀ C₂ C₃ := by
      rw [G.map_comp (thickObj 3 0) (thickObj 3 2) (thickObj 3 3), ← Category.assoc,
        ← Category.assoc (G.map _ _)]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, Category.assoc, lift_snd,
          SSet.comp_const, SSet.const_comp]
    change φ.app (op ⦋1⦌) (ComposableArrows.mk₁ _) = _
    rw [← thickFace_δ3.{u}]
    have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hCompNat (op ⦋1⦌))
      (((cosimplicialThickening.{u + 2}.map (SimplexCategory.δ (3 : Fin 4))).map
        (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.edge)
    exact hApp.trans (congrArg ((lift (𝟙 _) (SSet.const f23_v) ≫ eComp SSet.{u + 2} C₀ C₂ C₃).app (op ⦋1⦌))
      (hTrans (hFace 3).symm rfl rfl))
  have hS2 : (C₀ ⟶[SSet.{u + 2}] C₃).δ (1 : Fin 2) e₂ = (C₀ ⟶[SSet.{u + 2}] C₃).δ (1 : Fin 2) E₂.edge :=
    congrArg _ hF2.symm
  have hT2 : (C₀ ⟶[SSet.{u + 2}] C₃).δ (0 : Fin 2) e₂ = (C₀ ⟶[SSet.{u + 2}] C₃).δ (0 : Fin 2) E₂.edge :=
    congrArg _ hF2.symm
  have hT0 : (C₀ ⟶[SSet.{u + 2}] C₃).δ (0 : Fin 2) e₀ = (C₀ ⟶[SSet.{u + 2}] C₃).δ (0 : Fin 2) E₀.edge :=
    congrArg _ hF0.symm
  have hT1 : (C₀ ⟶[SSet.{u + 2}] C₃).δ (0 : Fin 2) e₁ = (C₀ ⟶[SSet.{u + 2}] C₃).δ (0 : Fin 2) E₁.edge :=
    congrArg _ hF1.symm
  refine ⟨⟨e₂, rfl, rfl⟩,
    ⟨e₀, (congrArg _ hF0.symm).trans (E₀.src_eq.trans (E₂.tgt_eq.symm.trans hT2.symm)), rfl⟩,
    ⟨e₁, (congrArg _ hF1.symm).trans (E₁.src_eq.trans (E₂.src_eq.symm.trans hS2.symm)), rfl⟩,
    ⟨e₃, (congrArg _ hF3.symm).trans (E₃.src_eq.trans (E₁.tgt_eq.symm.trans hT1.symm)),
         (congrArg _ hF3.symm).trans (E₃.tgt_eq.trans (E₀.tgt_eq.symm.trans hT0.symm))⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  have hCong : ∀ {X : SSet.{u + 2}} [X.Quasicategory] {a b c d a' b' c' d' : X _⦋0⦌}
      (f₁ : Edge a b) (f₂ : Edge b d) (g₁ : Edge a c) (g₂ : Edge c d)
      (f₁' : Edge a' b') (f₂' : Edge b' d') (g₁' : Edge a' c') (g₂' : Edge c' d'),
      f₁.edge = f₁'.edge → f₂.edge = f₂'.edge → g₁.edge = g₁'.edge → g₂.edge = g₂'.edge →
      homMk f₁ ≫ homMk f₂ = homMk g₁ ≫ homMk g₂ →
      homMk f₁' ≫ homMk f₂' = homMk g₁' ≫ homMk g₂' := by
    intro X _ a b c d a' b' c' d' f₁ f₂ g₁ g₂ f₁' f₂' g₁' g₂' h1 h2 h3 h4 hEq
    obtain rfl : a = a' := by rw [← f₁.src_eq, h1, f₁'.src_eq]
    obtain rfl : b = b' := by rw [← f₁.tgt_eq, h1, f₁'.tgt_eq]
    obtain rfl : c = c' := by rw [← g₁.tgt_eq, h3, g₁'.tgt_eq]
    obtain rfl : d = d' := by rw [← f₂.tgt_eq, h2, f₂'.tgt_eq]
    obtain rfl := Edge.ext h1; obtain rfl := Edge.ext h2
    obtain rfl := Edge.ext h3; obtain rfl := Edge.ext h4
    exact hEq
  exact hCong (X := (C₀ ⟶[SSet.{u + 2}] C₃)) E₂ E₀ E₁ E₃ _ _ _ _ hF2 hF0 hF1 hF3 hSq

set_option maxHeartbeats 600000 in
/-- Evaluates `catInfinity_threeSimplex_square_faces` directly in `HomotopyCategory (catInfinity.lift C₃)`
when vertex `0` of `σ` is `qcPoint`. -/
private theorem catInfinity_threeSimplex_square_evalPoint
    (σ : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hC0 : (SSet.yonedaEquiv σ).obj (thickObj 3 0) = qcPoint.{u}) :
    let G : cosimplicialThickening.{u + 2}.obj ⦋3⦌ ⟶ catInfinitySimplicial.{u + 1} :=
      SSet.yonedaEquiv σ
    let C₁ : SmallQuasicategory.{u + 1} := G.obj (thickObj 3 1)
    let C₂ : SmallQuasicategory.{u + 1} := G.obj (thickObj 3 2)
    let C₃ : SmallQuasicategory.{u + 1} := G.obj (thickObj 3 3)
    let p01 := thickPath.{u + 2} (n := 3) 0 1 (by decide)
    let p23 := thickPath.{u + 2} (n := 3) 2 3 (by decide)
    let f01_v : (qcPoint.{u} ⟶[SSet.{u + 2}] C₁) _⦋0⦌ :=
      (eqToHom (by rw [hC0]) : (G.obj (thickObj 3 0) ⟶[SSet.{u + 2}] C₁) ⟶
        (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
        ((G.map (thickObj 3 0) (thickObj 3 1)).app (op ⦋0⦌) (thickVert p01))
    let f01 : qcPoint.{u}.1 ⟶ C₁.1 := catInfinity.homVertexEquiv qcPoint.{u} C₁ f01_v
    let f23_v : (C₂ ⟶[SSet.{u + 2}] C₃) _⦋0⦌ :=
      (G.map (thickObj 3 2) (thickObj 3 3)).app (op ⦋0⦌) (thickVert p23)
    let f23 : C₂.1 ⟶ C₃.1 := catInfinity.homVertexEquiv C₂ C₃ f23_v
    have hFace (k : Fin 4) :
        SSet.yonedaEquiv (stdSimplex.δ k ≫ σ) = cosimplicialThickening.map (SimplexCategory.δ k) ≫ G :=
      yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.δ k) σ
    let a₂ : (catInfinity.lift C₃) _⦋1⦌ :=
      (evalPointHom C₃).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (stdSimplex.δ (2 : Fin 4) ≫ σ)
          (by rw [hFace 2]; exact hC0) (by rw [hFace 2]; rfl))
    let a₀ : (catInfinity.lift C₃) _⦋1⦌ :=
      (catInfinity.homInclusion C₁ C₃ ≫
        evalAtVertex (show (catInfinity.lift C₁) _⦋0⦌ from
          ULift.up.{u + 2, u + 1} (f01.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
          (catInfinity.lift C₃)).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (stdSimplex.δ (0 : Fin 4) ≫ σ)
          (by rw [hFace 0]; rfl) (by rw [hFace 0]; rfl))
    let a₁ : (catInfinity.lift C₃) _⦋1⦌ :=
      (evalPointHom C₃).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (stdSimplex.δ (1 : Fin 4) ≫ σ)
          (by rw [hFace 1]; exact hC0) (by rw [hFace 1]; rfl))
    let a₃ : (catInfinity.lift C₃) _⦋1⦌ :=
      (evalPointHom C₂ ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map f23).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (stdSimplex.δ (3 : Fin 4) ≫ σ)
          (by rw [hFace 3]; exact hC0) (by rw [hFace 3]; rfl))
    ∃ (ha₂ : Edge ((catInfinity.lift C₃).δ (1 : Fin 2) a₂) ((catInfinity.lift C₃).δ (0 : Fin 2) a₂))
      (ha₀ : Edge ((catInfinity.lift C₃).δ (0 : Fin 2) a₂) ((catInfinity.lift C₃).δ (0 : Fin 2) a₀))
      (ha₁ : Edge ((catInfinity.lift C₃).δ (1 : Fin 2) a₂) ((catInfinity.lift C₃).δ (0 : Fin 2) a₁))
      (ha₃ : Edge ((catInfinity.lift C₃).δ (0 : Fin 2) a₁) ((catInfinity.lift C₃).δ (0 : Fin 2) a₀)),
      ha₂.edge = a₂ ∧ ha₀.edge = a₀ ∧ ha₁.edge = a₁ ∧ ha₃.edge = a₃ ∧
      homMk ha₂ ≫ homMk ha₀ = homMk ha₁ ≫ homMk ha₃ := by
  intro G C₁ C₂ C₃ p01 p23 f01_v f01 f23_v f23 hFace a₂ a₀ a₁ a₃
  obtain ⟨he₂, he₀, he₁, he₃, h2, h0, h1, h3, hSq⟩ := catInfinity_threeSimplex_square_faces σ
  let C₀ : SmallQuasicategory.{u + 1} := G.obj (thickObj 3 0)
  have hC0' : C₀ = qcPoint.{u} := hC0
  let ev : (C₀ ⟶[SSet.{u + 2}] C₃) ⟶ catInfinity.lift C₃ :=
    eqToHom (by rw [hC0']) ≫ evalPointHom C₃
  have hPush : homMk (he₂.map ev) ≫ homMk (he₀.map ev) = homMk (he₁.map ev) ≫ homMk (he₃.map ev) := by
    have h := congrArg (mapHomotopyCategory ev).map hSq
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  have hCast {X Y : SmallQuasicategory.{u + 1}} (hX : X = qcPoint.{u})
      (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
      (h0τ : (SSet.yonedaEquiv τ).obj (thickObj 2 0) = X)
      (h2τ : (SSet.yonedaEquiv τ).obj (thickObj 2 2) = Y) :
      (eqToHom (by rw [hX]) : (X ⟶[SSet.{u + 2}] Y) ⟶ (qcPoint.{u} ⟶[SSet.{u + 2}] Y)).app (op ⦋1⦌)
        (twoSimplexHomEdge1 τ h0τ h2τ) = twoSimplexHomEdge1 τ (h0τ.trans hX) h2τ := by
    subst hX; simp [twoSimplexHomEdge1]
  have hCastCompL : ∀ {X : SmallQuasicategory.{u + 1}} (hX : X = qcPoint.{u})
      (v : (X ⟶[SSet.{u + 2}] C₁) _⦋0⦌),
      lift (SSet.const v) (𝟙 (C₁ ⟶[SSet.{u + 2}] C₃)) ≫ eComp SSet.{u + 2} X C₁ C₃ ≫
        (eqToHom (by rw [hX]) : (X ⟶[SSet.{u + 2}] C₃) ⟶ (qcPoint.{u} ⟶[SSet.{u + 2}] C₃)) =
      lift (SSet.const ((eqToHom (by rw [hX]) : (X ⟶[SSet.{u + 2}] C₁) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌) v))
        (𝟙 (C₁ ⟶[SSet.{u + 2}] C₃)) ≫ eComp SSet.{u + 2} qcPoint.{u} C₁ C₃ := by
    rintro _ rfl v; simp
  have hCastCompR : ∀ {X : SmallQuasicategory.{u + 1}} (hX : X = qcPoint.{u})
      (v : (C₂ ⟶[SSet.{u + 2}] C₃) _⦋0⦌),
      lift (𝟙 (X ⟶[SSet.{u + 2}] C₂)) (SSet.const v) ≫ eComp SSet.{u + 2} X C₂ C₃ ≫
        (eqToHom (by rw [hX]) : (X ⟶[SSet.{u + 2}] C₃) ⟶ (qcPoint.{u} ⟶[SSet.{u + 2}] C₃)) =
      (eqToHom (by rw [hX]) : (X ⟶[SSet.{u + 2}] C₂) ⟶ (qcPoint.{u} ⟶[SSet.{u + 2}] C₂)) ≫
        lift (𝟙 (qcPoint.{u} ⟶[SSet.{u + 2}] C₂)) (SSet.const v) ≫ eComp SSet.{u + 2} qcPoint.{u} C₂ C₃ := by
    rintro _ rfl v; simp
  have ha2_eq : (he₂.map ev).edge = a₂ := by
    rw [Edge.map_edge, h2]
    change (evalPointHom C₃).app (op ⦋1⦌)
      ((eqToHom (by rw [hC0']) : (C₀ ⟶[SSet.{u + 2}] C₃) ⟶ (qcPoint.{u} ⟶[SSet.{u + 2}] C₃)).app (op ⦋1⦌) _) = _
    rw [hCast hC0']
  have ha1_eq : (he₁.map ev).edge = a₁ := by
    rw [Edge.map_edge, h1]
    change (evalPointHom C₃).app (op ⦋1⦌)
      ((eqToHom (by rw [hC0']) : (C₀ ⟶[SSet.{u + 2}] C₃) ⟶ (qcPoint.{u} ⟶[SSet.{u + 2}] C₃)).app (op ⦋1⦌) _) = _
    rw [hCast hC0']
  have ha0_eq : (he₀.map ev).edge = a₀ := by
    rw [Edge.map_edge, h0]
    have hComp := congrArg (· ≫ evalPointHom C₃)
      (hCastCompL hC0' ((G.map (thickObj 3 0) (thickObj 3 1)).app (op ⦋0⦌) (thickVert p01)))
    have hSym : (catInfinity.homVertexEquiv qcPoint.{u} C₁).symm f01 = f01_v :=
      Equiv.symm_apply_apply _ _
    have hEval := evalPointHom_eComp_left (C₁ := C₁) (C₃ := C₃) f01
    rw [hSym] at hEval
    have hTot : lift (SSet.const ((G.map (thickObj 3 0) (thickObj 3 1)).app (op ⦋0⦌) (thickVert p01)))
        (𝟙 (C₁ ⟶[SSet.{u + 2}] C₃)) ≫ eComp SSet.{u + 2} C₀ C₁ C₃ ≫ ev =
        catInfinity.homInclusion C₁ C₃ ≫
          evalAtVertex (show (catInfinity.lift C₁) _⦋0⦌ from
            ULift.up.{u + 2, u + 1} (f01.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
            (catInfinity.lift C₃) := by
      dsimp only [ev]
      rw [reassoc_of% (hCastCompL hC0' ((G.map (thickObj 3 0) (thickObj 3 1)).app (op ⦋0⦌) (thickVert p01))),
        hEval]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hTot (op ⦋1⦌)) _
  have ha3_eq : (he₃.map ev).edge = a₃ := by
    rw [Edge.map_edge, h3]
    have hSym : (catInfinity.homVertexEquiv C₂ C₃).symm f23 = f23_v :=
      Equiv.symm_apply_apply _ _
    have hEval := evalPointHom_eComp_right (C₂ := C₂) (C₃ := C₃) f23
    rw [hSym] at hEval
    have hTot : lift (𝟙 (C₀ ⟶[SSet.{u + 2}] C₂)) (SSet.const f23_v) ≫ eComp SSet.{u + 2} C₀ C₂ C₃ ≫ ev =
        (eqToHom (by rw [hC0']) : (C₀ ⟶[SSet.{u + 2}] C₂) ⟶ (qcPoint.{u} ⟶[SSet.{u + 2}] C₂)) ≫
          evalPointHom C₂ ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map f23 := by
      dsimp only [ev]
      rw [reassoc_of% (hCastCompR hC0' f23_v), hEval]
    have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hTot (op ⦋1⦌))
      (twoSimplexHomEdge1 (stdSimplex.δ (3 : Fin 4) ≫ σ) (by rw [hFace 3]; rfl) (by rw [hFace 3]; rfl))
    refine hApp.trans ?_
    change (evalPointHom C₂ ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map f23).app (op ⦋1⦌)
      ((eqToHom (by rw [hC0']) : (C₀ ⟶[SSet.{u + 2}] C₂) ⟶ (qcPoint.{u} ⟶[SSet.{u + 2}] C₂)).app (op ⦋1⦌) _) = _
    rw [hCast hC0']
  have hS2 : (catInfinity.lift C₃).δ (1 : Fin 2) a₂ = (catInfinity.lift C₃).δ (1 : Fin 2) (he₂.map ev).edge :=
    congrArg _ ha2_eq.symm
  have hT2 : (catInfinity.lift C₃).δ (0 : Fin 2) a₂ = (catInfinity.lift C₃).δ (0 : Fin 2) (he₂.map ev).edge :=
    congrArg _ ha2_eq.symm
  have hT0 : (catInfinity.lift C₃).δ (0 : Fin 2) a₀ = (catInfinity.lift C₃).δ (0 : Fin 2) (he₀.map ev).edge :=
    congrArg _ ha0_eq.symm
  have hT1 : (catInfinity.lift C₃).δ (0 : Fin 2) a₁ = (catInfinity.lift C₃).δ (0 : Fin 2) (he₁.map ev).edge :=
    congrArg _ ha1_eq.symm
  refine ⟨⟨a₂, rfl, rfl⟩,
    ⟨a₀, (congrArg _ ha0_eq.symm).trans ((he₀.map ev).src_eq.trans ((he₂.map ev).tgt_eq.symm.trans hT2.symm)), rfl⟩,
    ⟨a₁, (congrArg _ ha1_eq.symm).trans ((he₁.map ev).src_eq.trans ((he₂.map ev).src_eq.symm.trans hS2.symm)), rfl⟩,
    ⟨a₃, (congrArg _ ha3_eq.symm).trans ((he₃.map ev).src_eq.trans ((he₁.map ev).tgt_eq.symm.trans hT1.symm)),
         (congrArg _ ha3_eq.symm).trans ((he₃.map ev).tgt_eq.trans ((he₀.map ev).tgt_eq.symm.trans hT0.symm))⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  have hCong : ∀ {X : SSet.{u + 2}} [X.Quasicategory] {a b c d a' b' c' d' : X _⦋0⦌}
      (f₁ : Edge a b) (f₂ : Edge b d) (g₁ : Edge a c) (g₂ : Edge c d)
      (f₁' : Edge a' b') (f₂' : Edge b' d') (g₁' : Edge a' c') (g₂' : Edge c' d'),
      f₁.edge = f₁'.edge → f₂.edge = f₂'.edge → g₁.edge = g₁'.edge → g₂.edge = g₂'.edge →
      homMk f₁ ≫ homMk f₂ = homMk g₁ ≫ homMk g₂ →
      homMk f₁' ≫ homMk f₂' = homMk g₁' ≫ homMk g₂' := by
    intro X _ a b c d a' b' c' d' f₁ f₂ g₁ g₂ f₁' f₂' g₁' g₂' h1' h2' h3' h4' hEq
    obtain rfl : a = a' := by rw [← f₁.src_eq, h1', f₁'.src_eq]
    obtain rfl : b = b' := by rw [← f₁.tgt_eq, h1', f₁'.tgt_eq]
    obtain rfl : c = c' := by rw [← g₁.tgt_eq, h3', g₁'.tgt_eq]
    obtain rfl : d = d' := by rw [← f₂.tgt_eq, h2', f₂'.tgt_eq]
    obtain rfl := Edge.ext h1'; obtain rfl := Edge.ext h2'
    obtain rfl := Edge.ext h3'; obtain rfl := Edge.ext h4'
    exact hEq
  exact hCong (he₂.map ev) (he₀.map ev) (he₁.map ev) (he₃.map ev) _ _ _ _ ha2_eq ha0_eq ha1_eq ha3_eq hPush

end ThreeSimplexSquare

end

end HigherToposTheory.EtaleSliceFullFaithfulness
