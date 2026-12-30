module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep4e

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

section Step3dAssembly

set_option maxHeartbeats 800000 in
/-- A square `sq : Δ[1] ⊗ Δ[1] ⟶ Y` in a quasicategory yields a commutative square in `Ho(Y)`:
`left ≫ bot = top ≫ right`. -/
private theorem homotopySquare_comm {Y : SSet.{v}} [Y.Quasicategory]
    (sq : (Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) ⟶ Y) :
    let left := Edge.mk' (SSet.yonedaEquiv
      (lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq))
    let bot := Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{v})) ≫ sq))
    let top := Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{v})) ≫ sq))
    let right := Edge.mk' (SSet.yonedaEquiv
      (lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq))
    ∃ (hLB : Y.δ (0 : Fin 2) left.edge = Y.δ (1 : Fin 2) bot.edge)
      (hTR : Y.δ (0 : Fin 2) top.edge = Y.δ (1 : Fin 2) right.edge)
      (hLT : Y.δ (1 : Fin 2) left.edge = Y.δ (1 : Fin 2) top.edge)
      (hBR : Y.δ (0 : Fin 2) bot.edge = Y.δ (0 : Fin 2) right.edge),
      homMk left ≫ eqToHom (congrArg HomotopyCategory.mk hLB) ≫ homMk bot =
        eqToHom (congrArg HomotopyCategory.mk hLT) ≫ homMk top ≫
          eqToHom (congrArg HomotopyCategory.mk hTR) ≫ homMk right ≫
          eqToHom (congrArg HomotopyCategory.mk hBR.symm) := by
  intro left bot top right
  let σ_low : (Δ[2] : SSet.{v}) ⟶ Y :=
    lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2)) ≫ sq
  let σ_high : (Δ[2] : SSet.{v}) ⟶ Y :=
    lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2)) ≫ sq
  have hFace (f : (Δ[2] : SSet.{v}) ⟶ (Δ[1] : SSet.{v})) (g : (Δ[2] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}))
      (k : Fin 3) (f' g' : (Δ[1] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}))
      (hf : stdSimplex.δ k ≫ f = f') (hg : stdSimplex.δ k ≫ g = g') :
      Y.δ k (SSet.yonedaEquiv (lift f g ≫ sq)) = SSet.yonedaEquiv (lift f' g' ≫ sq) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, hf, hg]
  have hσ1_δ2 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{v}) :=
    (stdSimplex.map_comp _ _).symm.trans
      ((congrArg stdSimplex.map (SimplexCategory.δ_comp_σ_succ (i := (1 : Fin 2)))).trans
        (CategoryTheory.Functor.map_id _ _))
  have hσ0_δ2 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hσ1_δ0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hσ0_δ0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{v}) :=
    (stdSimplex.map_comp _ _).symm.trans
      ((congrArg stdSimplex.map (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 2)))).trans
        (CategoryTheory.Functor.map_id _ _))
  have hσ1_δ1 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{v}) :=
    (stdSimplex.map_comp _ _).symm.trans
      ((congrArg stdSimplex.map (SimplexCategory.δ_comp_σ_self (i := (1 : Fin 2)))).trans
        (CategoryTheory.Functor.map_id _ _))
  have hσ0_δ1 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{v}) :=
    (stdSimplex.map_comp _ _).symm.trans
      ((congrArg stdSimplex.map (SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 2)))).trans
        (CategoryTheory.Functor.map_id _ _))
  have hLow2 : Y.δ (2 : Fin 3) (SSet.yonedaEquiv σ_low) = left.edge := hFace _ _ 2 _ _ hσ1_δ2 hσ0_δ2
  have hLow0 : Y.δ (0 : Fin 3) (SSet.yonedaEquiv σ_low) = bot.edge := hFace _ _ 0 _ _ hσ1_δ0 hσ0_δ0
  have hLow1 : Y.δ (1 : Fin 3) (SSet.yonedaEquiv σ_low) =
      SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{v})) (𝟙 (Δ[1] : SSet.{v})) ≫ sq) := hFace _ _ 1 _ _ hσ1_δ1 hσ0_δ1
  have hHigh2 : Y.δ (2 : Fin 3) (SSet.yonedaEquiv σ_high) = top.edge := hFace _ _ 2 _ _ hσ0_δ2 hσ1_δ2
  have hHigh0 : Y.δ (0 : Fin 3) (SSet.yonedaEquiv σ_high) = right.edge := hFace _ _ 0 _ _ hσ0_δ0 hσ1_δ0
  have hHigh1 : Y.δ (1 : Fin 3) (SSet.yonedaEquiv σ_high) =
      SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{v})) (𝟙 (Δ[1] : SSet.{v})) ≫ sq) := hFace _ _ 1 _ _ hσ0_δ1 hσ1_δ1
  let diag := Edge.mk' (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{v})) (𝟙 (Δ[1] : SSet.{v})) ≫ sq))
  have hLB : Y.δ (0 : Fin 2) left.edge = Y.δ (1 : Fin 2) bot.edge := by
    rw [← hLow2, ← hLow0]
    exact congrArg (fun f ↦ f (SSet.yonedaEquiv σ_low)) (Y.δ_comp_δ (i := 0) (j := 1) (Fin.zero_le _))
  have hTR : Y.δ (0 : Fin 2) top.edge = Y.δ (1 : Fin 2) right.edge := by
    rw [← hHigh2, ← hHigh0]
    exact congrArg (fun f ↦ f (SSet.yonedaEquiv σ_high)) (Y.δ_comp_δ (i := 0) (j := 1) (Fin.zero_le _))
  have hL_src : Y.δ (1 : Fin 2) left.edge = Y.δ (1 : Fin 2) diag.edge := by
    change Y.δ (1 : Fin 2) left.edge = Y.δ (1 : Fin 2) (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{v})) (𝟙 (Δ[1] : SSet.{v})) ≫ sq))
    rw [← hLow2, ← hLow1]
    exact congrArg (fun f ↦ f (SSet.yonedaEquiv σ_low)) (Y.δ_comp_δ (i := 1) (j := 1) le_rfl)
  have hT_src : Y.δ (1 : Fin 2) top.edge = Y.δ (1 : Fin 2) diag.edge := by
    change Y.δ (1 : Fin 2) top.edge = Y.δ (1 : Fin 2) (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{v})) (𝟙 (Δ[1] : SSet.{v})) ≫ sq))
    rw [← hHigh2, ← hHigh1]
    exact congrArg (fun f ↦ f (SSet.yonedaEquiv σ_high)) (Y.δ_comp_δ (i := 1) (j := 1) le_rfl)
  have hB_tgt : Y.δ (0 : Fin 2) bot.edge = Y.δ (0 : Fin 2) diag.edge := by
    change Y.δ (0 : Fin 2) bot.edge = Y.δ (0 : Fin 2) (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{v})) (𝟙 (Δ[1] : SSet.{v})) ≫ sq))
    rw [← hLow0, ← hLow1]
    exact congrArg (fun f ↦ f (SSet.yonedaEquiv σ_low)) (Y.δ_comp_δ (i := 0) (j := 0) le_rfl).symm
  have hR_tgt : Y.δ (0 : Fin 2) right.edge = Y.δ (0 : Fin 2) diag.edge := by
    change Y.δ (0 : Fin 2) right.edge = Y.δ (0 : Fin 2) (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{v})) (𝟙 (Δ[1] : SSet.{v})) ≫ sq))
    rw [← hHigh0, ← hHigh1]
    exact congrArg (fun f ↦ f (SSet.yonedaEquiv σ_high)) (Y.δ_comp_δ (i := 0) (j := 0) le_rfl).symm
  have hLT : Y.δ (1 : Fin 2) left.edge = Y.δ (1 : Fin 2) top.edge := hL_src.trans hT_src.symm
  have hBR : Y.δ (0 : Fin 2) bot.edge = Y.δ (0 : Fin 2) right.edge := hB_tgt.trans hR_tgt.symm
  refine ⟨hLB, hTR, hLT, hBR, ?_⟩
  let eL : Edge (Y.δ (1 : Fin 2) diag.edge) (Y.δ (0 : Fin 2) left.edge) :=
    ⟨left.edge, hL_src, rfl⟩
  let eB : Edge (Y.δ (0 : Fin 2) left.edge) (Y.δ (0 : Fin 2) diag.edge) :=
    ⟨bot.edge, hLB.symm, hB_tgt⟩
  let eT : Edge (Y.δ (1 : Fin 2) diag.edge) (Y.δ (0 : Fin 2) top.edge) :=
    ⟨top.edge, hT_src, rfl⟩
  let eR : Edge (Y.δ (0 : Fin 2) top.edge) (Y.δ (0 : Fin 2) diag.edge) :=
    ⟨right.edge, hTR.symm, hR_tgt⟩
  have hCompLow : homMk eL ≫ homMk eB = homMk diag :=
    SSet.HomotopyCategory.homMk_comp_homMk ⟨SSet.yonedaEquiv σ_low, hLow2, hLow0, hLow1⟩
  have hCompHigh : homMk eT ≫ homMk eR = homMk diag :=
    SSet.HomotopyCategory.homMk_comp_homMk ⟨SSet.yonedaEquiv σ_high, hHigh2, hHigh0, hHigh1⟩
  have hCastEdge : ∀ {a₁ b₁ a₂ b₂ : Y _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂), e₁.edge = e₂.edge →
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
    rintro _ _ _ _ rfl rfl e₁ e₂ h; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact congrArg homMk (Edge.ext h)
  have h1 := hCastEdge hL_src.symm rfl eL left rfl
  have h2 := hCastEdge hLB hB_tgt.symm eB bot rfl
  have h3 := hCastEdge hT_src.symm rfl eT top rfl
  have h4 := hCastEdge hTR hR_tgt.symm eR right rfl
  have hEq : homMk eL ≫ homMk eB = homMk eT ≫ homMk eR := hCompLow.trans hCompHigh.symm
  rw [← h1, ← h2, ← h3, ← h4]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.comp_id, Category.id_comp]
  rw [reassoc_of% hEq]

private theorem mem_componentSubcomplex_vertex {X : SSet.{v}} {P : X _⦋0⦌ → Prop}
    (x : (componentSubcomplex X P) _⦋0⦌) : P ((componentSubcomplex X P).ι.app (op ⦋0⦌) x) := by
  have hv := (mem_componentSubcomplex_iff.1 x.2) 0
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))
  rw [hid, op_id, X.map_id] at hv
  exact hv

private theorem isIso_homMk_of_isFinal {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hx : IsFinal C x) (hy : IsFinal C y) (e : SSet.Edge x y) : IsIso (homMk e) :=
  (isTruncatedMorphism_neg_two_iff_isIso e).1 ((isTruncatedObject_source_iff_isTruncatedMorphism
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hy) e).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hx))

private theorem isFinal_of_homotopyIso {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) (hy : IsFinal C y) : IsFinal C x := by
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom e.hom
  have hfIso : IsIso (homMk f) := hf.symm ▸ inferInstance
  exact (isTruncatedObject_neg_two_iff_isFinal x).1
    ((isTruncatedObject_source_iff_isTruncatedMorphism
      ((isTruncatedObject_neg_two_iff_isFinal y).2 hy) f).2
      ((isTruncatedMorphism_neg_two_iff_isIso f).2 hfIso))

set_option maxHeartbeats 3000000 in
/-- Given a section `s : S ⟶ Q_0.left` of `Q_0.hom`, extracts the underlying Cartesian section
`s₀ : S ⟶ L.obj (Fun(Δ¹, X))`, the universal family `ev_G : G ⊗ Δ[1] ⟶ L.obj (Fun(Δ¹, X))`,
the 2-simplex `Θ : G ⊗ Δ[2] ⟶ L.obj (Fun(Δ¹, X))`, the object `W'`, and the comparison map
`Ψ : G ⟶ fixedTargetArrowFiber (SSet.const (ULift.up W'))` strictly over `S`. -/
private theorem exists_partB_Theta_Psi_with_s0 {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (t₀ : X _⦋0⦌) (ht₀ : IsFinal X t₀) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let S := sliceBase X
    let hpL : IsCartesianFibration (L.map (targetEval X)) :=
      isCartesianFibration_ulift (isCartesianFibration_targetEval hX)
    let Z : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.natural _ hpL) (L.map (targetEval X))
    let hZ : MarkedSSet.markedAnodyne.rlp Z.hom := MarkedSSet.rlp_markedAnodyne_naturalHom hpL
    let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
    let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
    let d₀ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    let d₁ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    ∀ (s : S ⟶ Q_0.left) (hs : s ≫ Q_0.hom = 𝟙 S),
      let G_raw := pullback s d₀.left
      let P_G : G_raw _⦋0⦌ → Prop := fun y ↦
        let v : S _⦋0⦌ := (pullback.fst s d₀.left).app (op ⦋0⦌) y
        let q₀ : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
            (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
          SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y ≫ pullback.snd s d₀.left ≫ d₁.left) (𝟙 _)
            (by
              rw [Category.assoc, Category.assoc]
              have hW1 : d₁.left ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z = Q_1.hom := Over.w d₁
              have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
              rw [hW1, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
                Category.assoc, hs, Category.comp_id, Category.id_comp, SSet.yonedaEquiv_symm_comp,
                SSet.yonedaEquiv_symm_zero]))
        IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
          (vertexOfQ0Fiber Z hZ v q₀)
      let G : SSet.{u + 2} := componentSubcomplex G_raw P_G
      let p_G : G ⟶ S := (componentSubcomplex G_raw P_G).ι ≫ pullback.fst s d₀.left
      ∃ (s₀ : S ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X))
        (ev_G : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X))
        (K_t : S ⊗ (Δ[1] : SSet.{u + 2}) ⟶ S)
        (Θ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)),
        let W'_L : S _⦋0⦌ := (L.map (arrowEndpoint X 0)).app (op ⦋0⦌) (s₀.app (op ⦋0⦌) (ULift.up t₀))
        ∃ (Ψ : G ⟶ fixedTargetArrowFiber (SSet.const W'_L : (Δ[0] : SSet.{u + 2}) ⟶ S))
          (H_Ψ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶ S),
          -- `s₀` properties
          (s₀ ≫ L.map (targetEval X) = 𝟙 S) ∧
          (∀ e : (Δ[1] : SSet.{u + 2}) ⟶ S, IsCartesianEdge (L.map (targetEval X)) (e ≫ s₀)) ∧
          (∀ v : S _⦋0⦌,
            let q_s : (pullback Q_0.hom (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
              SSet.yonedaEquiv (pullback.lift (SSet.const v ≫ s) (𝟙 _)
                (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]))
            s₀.app (op ⦋0⦌) v =
              (pullback.fst Z.hom (MarkedSSet.sharp.map (SSet.const v))).hom.app (op ⦋0⦌)
                (vertexOfQ0Fiber Z hZ v q_s)) ∧
          -- `ev_G` properties
          (ev_G ≫ L.map (targetEval X) = fst G (Δ[1] : SSet.{u + 2}) ≫ p_G) ∧
          (SSet.ι₁ ≫ ev_G = p_G ≫ s₀) ∧
          (∀ v : S _⦋0⦌,
            let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
            let iFib : pullback p_G b ⟶ G := pullback.fst p_G b
            let qFib : pullback p_G b ⟶ pullback Q_1.hom b :=
              pullback.lift (iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left)
                (pullback.snd p_G b)
                (by
                  have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
                  rw [Category.assoc, Category.assoc, ← hW0, ← Category.assoc (pullback.snd s d₀.left),
                    ← pullback.condition, Category.assoc, hs, Category.comp_id, ← Category.assoc]
                  exact pullback.condition (f := p_G) (g := b))
            ((iFib ▷ (Δ[1] : SSet.{u + 2})) ≫ ev_G) =
              (β_ (pullback p_G b) (Δ[1] : SSet.{u + 2})).hom ≫
                ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ pullback p_G b) ≫
                MonoidalClosed.uncurry (qFib ≫
                  (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
                  (equivalenceCore _).ι) ≫
                (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom) ∧
          -- `K_t` properties
          (SSet.ι₀ ≫ K_t = 𝟙 S) ∧
          (SSet.ι₁ ≫ K_t = SSet.const (ULift.up t₀)) ∧
          -- `Θ` properties
          (Θ ≫ L.map (targetEval X) = (G ◁ stdSimplex.σ (0 : Fin 2)) ≫ (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t) ∧
          ((G ◁ stdSimplex.δ (2 : Fin 3)) ≫ Θ = ev_G) ∧
          ((G ◁ stdSimplex.δ (0 : Fin 3)) ≫ Θ = (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀) ∧
          -- `Ψ` and `H_Ψ` properties
          (Ψ ≫ arrowTargetPullbackSource (SSet.const W'_L) = p_G) ∧
          ((G ◁ stdSimplex.δ (2 : Fin 3)) ≫ H_Ψ =
            (β_ G (Δ[1] : SSet.{u + 2})).hom ≫
              MonoidalClosed.uncurry (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X)) ∧
          ((G ◁ stdSimplex.δ (0 : Fin 3)) ≫ H_Ψ =
            (β_ G (Δ[1] : SSet.{u + 2})).hom ≫
              MonoidalClosed.uncurry (Ψ ≫ pullback.fst (arrowEndpoint S 1) (SSet.const W'_L))) ∧
          ((G ◁ stdSimplex.δ (1 : Fin 3)) ≫ H_Ψ =
            (G ◁ stdSimplex.δ (1 : Fin 3)) ≫ Θ ≫ L.map (arrowEndpoint X 0)) ∧
          (s₀ = lift (𝟙 S) (SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))) ≫
            ((MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) (Over.mk (𝟙 S)) Z).symm
              (Over.homMk s hs)).left.hom) ∧
          (∀ g : G _⦋0⦌,
            IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
              (lift (SSet.const g) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
                ((G ◁ stdSimplex.δ (2 : Fin 3)) ≫ H_Ψ)))))) := by
  intro L S hpL Z hZ Q_0 Q_1 d₀ d₁ s hs G_raw P_G G p_G
  have := hX.quasicategory_ambient
  have : S.Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : InnerFibration (L.map (targetEval X)) := hpL.innerFibration
  have : (L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)).Quasicategory :=
    quasicategory_of_innerFibration (L.map (targetEval X))
  -- Step 1: Unpack `s` to a marked map `sM : sharp.obj S ⊗ flat.obj (L Δ[0]) ⟶ Z.left` and restrict to `s₀`.
  let sOver : Over.mk (𝟙 S) ⟶ Q_0 := Over.homMk s hs
  let sFam : MarkedSSet.diagramParameter ((MarkedSSet.sharpOver S).obj (Over.mk (𝟙 S)))
      (MarkedSSet.flat.obj (catInfinity.lift qcPoint.{u})) ⟶ Z :=
    (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) (Over.mk (𝟙 S)) Z).symm sOver
  let pt0 : (catInfinity.lift qcPoint.{u}) _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 0)
  let inclPt : MarkedSSet.sharp.obj S ⟶
      MarkedSSet.sharp.obj S ⊗ MarkedSSet.flat.obj (catInfinity.lift qcPoint.{u}) :=
    ⟨lift (𝟙 S) (SSet.const pt0), fun {e} _ ↦ ⟨trivial, ⟨pt0, by rw [Category.assoc, lift_snd, SSet.comp_const]⟩⟩⟩
  let s₀M : MarkedSSet.sharp.obj S ⟶ Z.left := inclPt ≫ sFam.left
  let s₀ : S ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) := s₀M.hom
  have hs₀_proj : s₀ ≫ L.map (targetEval X) = 𝟙 S := by
    have hw : sFam.left.hom ≫ Z.hom.hom = fst S _ ≫ 𝟙 S := congrArg MarkedSSet.Hom.hom (Over.w sFam)
    dsimp only [s₀, s₀M, inclPt]
    change lift (𝟙 S) (SSet.const pt0) ≫ sFam.left.hom ≫ Z.hom.hom = 𝟙 S
    rw [hw, Category.comp_id, lift_fst]
  have hs₀_cart : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ S, IsCartesianEdge (L.map (targetEval X)) (e ≫ s₀) := by
    intro e
    exact s₀M.map_mem (e := e) trivial
  have hs₀_vert : ∀ v : S _⦋0⦌,
      let q_s : (pullback Q_0.hom (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.const v ≫ s) (𝟙 _)
          (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]))
      s₀.app (op ⦋0⦌) v =
        (pullback.fst Z.hom (MarkedSSet.sharp.map (SSet.const v))).hom.app (op ⦋0⦌)
          (vertexOfQ0Fiber Z hZ v q_s) := by
    intro v q_s
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    have hFam := MarkedSSet.coefficientVertexCoreIso_family (catInfinity.lift qcPoint.{u}) Z hZ b
      (SSet.yonedaEquiv.symm q_s)
    have hAdjEq : (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (Δ[0] : SSet.{u + 2}))
          Q_0).symm
          (MarkedSSet.coefficientPointProbeHomEquiv (Δ[0] : SSet.{u + 2}) _ (SSet.yonedaEquiv.symm q_s))) =
        (Over.homMk b (Category.comp_id b) : Over.mk (𝟙 (Δ[0] : SSet.{u + 2}) ≫ b) ⟶ Over.mk (𝟙 S)) ≫ sOver := by
      rw [(Over.mapPullbackAdj b).homEquiv_counit]
      apply Over.OverMorphism.ext
      change SSet.yonedaEquiv.symm q_s ≫ pullback.fst Q_0.hom b = b ≫ s
      dsimp only [q_s]; rw [Equiv.symm_apply_apply, pullback.lift_fst]
    change _ = (β_ (catInfinity.lift qcPoint.{u}) (Δ[0] : SSet.{u + 2})).hom ≫
      ((MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) _ Z).symm
        (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (Δ[0] : SSet.{u + 2})) Q_0).symm
          (MarkedSSet.coefficientPointProbeHomEquiv (Δ[0] : SSet.{u + 2}) _ (SSet.yonedaEquiv.symm q_s)))).left.hom at hFam
    rw [hAdjEq, coefficientOverHomEquiv_symm_precomp] at hFam
    have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hFam (op ⦋0⦌))
      (⟨pt0, stdSimplex.obj₀Equiv.symm 0⟩ :
        ((catInfinity.lift qcPoint.{u}) ⊗ (Δ[0] : SSet.{u + 2})) _⦋0⦌)
    have hRhs : ((β_ (catInfinity.lift qcPoint.{u}) (Δ[0] : SSet.{u + 2})).hom ≫
        (MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map
          (Over.homMk b (Category.comp_id b) : Over.mk (𝟙 (Δ[0] : SSet.{u + 2}) ≫ b) ⟶ Over.mk (𝟙 S)))
          (𝟙 _) ≫ sFam).left.hom).app (op ⦋0⦌)
        (⟨pt0, stdSimplex.obj₀Equiv.symm 0⟩ :
          ((catInfinity.lift qcPoint.{u}) ⊗ (Δ[0] : SSet.{u + 2})) _⦋0⦌) =
        s₀.app (op ⦋0⦌) v := by
      change sFam.left.hom.app (op ⦋0⦌) (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), pt0) =
        sFam.left.hom.app (op ⦋0⦌) (v, pt0)
      rw [show b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v from SSet.yonedaEquiv_const v]
    exact hRhs.symm.trans hApp.symm
  -- Step 2: Unpack `G ⟶ Q_1.left` to `ev_G : G ⊗ Δ[1] ⟶ L.obj (Fun(Δ¹, X))`.
  have hgQ1_w : ((componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left) ≫ Q_1.hom = p_G := by
    have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
    rw [Category.assoc, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
      Category.assoc, hs, Category.comp_id]
  let gQ1 : Over.mk p_G ⟶ Q_1 := Over.homMk ((componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left) hgQ1_w
  let gFam := (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcArrow.{u}) (Over.mk p_G) Z).symm gQ1
  let ev_G : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) :=
    (G ◁ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫ gFam.left.hom
  have hevG_proj : ev_G ≫ L.map (targetEval X) = fst G (Δ[1] : SSet.{u + 2}) ≫ p_G := by
    have hw : gFam.left.hom ≫ Z.hom.hom = fst G _ ≫ p_G := congrArg MarkedSSet.Hom.hom (Over.w gFam)
    change ((G ◁ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫ gFam.left.hom) ≫ Z.hom.hom = _
    rw [Category.assoc, hw, whiskerLeft_fst_assoc]
  have hevG_ι₁ : SSet.ι₁ ≫ ev_G = p_G ≫ s₀ := by
    have hD0 : gQ1 ≫ d₀ = (Over.homMk p_G (Category.comp_id p_G) : Over.mk p_G ⟶ Over.mk (𝟙 S)) ≫ sOver := by
      apply Over.OverMorphism.ext
      change ((componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left) ≫ d₀.left = p_G ≫ s
      rw [Category.assoc, ← pullback.condition, Category.assoc]
    have hFamEq := congrArg (fun m ↦ m.left.hom)
      ((coefficientRestrictionMap_family (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z gQ1).symm.trans
        ((congrArg (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) (Over.mk p_G) Z).symm hD0).trans
          (coefficientOverHomEquiv_symm_precomp (catInfinity.lift qcPoint.{u})
            (Over.homMk p_G (Category.comp_id p_G) : Over.mk p_G ⟶ Over.mk (𝟙 S)) Z sOver)))
    change (G ◁ L.map (stdSimplex.δ (0 : Fin 2))) ≫ gFam.left.hom = (p_G ▷ _) ≫ sFam.left.hom at hFamEq
    have hι1 : SSet.ι₁ ≫ (G ◁ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) =
        lift (𝟙 G) (SSet.const pt0) ≫ (G ◁ L.map (stdSimplex.δ (0 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_fst, SSet.ι₁_fst, lift_fst]
      · simp only [SSet.ι₁, Category.assoc, lift_snd_assoc, whiskerLeft_snd]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ULift.ext; apply stdSimplex.ext; intro j; rfl
    dsimp only [ev_G, s₀, s₀M, inclPt]
    rw [← Category.assoc, hι1, Category.assoc, hFamEq, ← Category.assoc]
    change (lift (𝟙 G) (SSet.const pt0) ≫ (p_G ▷ _)) ≫ sFam.left.hom =
      (p_G ≫ lift (𝟙 S) (SSet.const pt0)) ≫ sFam.left.hom
    congr 1
  have hevG_fib : ∀ v : S _⦋0⦌,
      let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
      let iFib : pullback p_G b ⟶ G := pullback.fst p_G b
      let qFib : pullback p_G b ⟶ pullback Q_1.hom b :=
        pullback.lift (iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left)
          (pullback.snd p_G b)
          (by
            have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
            rw [Category.assoc, Category.assoc, ← hW0, ← Category.assoc (pullback.snd s d₀.left),
              ← pullback.condition, Category.assoc, hs, Category.comp_id, ← Category.assoc]
            exact pullback.condition (f := p_G) (g := b))
      ((iFib ▷ (Δ[1] : SSet.{u + 2})) ≫ ev_G) =
        (β_ (pullback p_G b) (Δ[1] : SSet.{u + 2})).hom ≫
          ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ pullback p_G b) ≫
          MonoidalClosed.uncurry (qFib ≫
            (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
            (equivalenceCore _).ι) ≫
          (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom := by
    intro v b iFib qFib
    have hFam := MarkedSSet.coefficientVertexCoreIso_family (catInfinity.lift qcArrow.{u}) Z hZ b qFib
    have hAdjEq : (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (pullback p_G b))
          Q_1).symm
          (MarkedSSet.coefficientPointProbeHomEquiv (pullback p_G b) _ qFib)) =
        (Over.homMk iFib (pullback.condition (f := p_G) (g := b)) :
          Over.mk (pullback.snd p_G b ≫ b) ⟶ Over.mk p_G) ≫ gQ1 := by
      rw [(Over.mapPullbackAdj b).homEquiv_counit]
      apply Over.OverMorphism.ext
      change qFib ≫ pullback.fst Q_1.hom b = iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left
      exact pullback.lift_fst _ _ _
    change _ = (β_ (catInfinity.lift qcArrow.{u}) (pullback p_G b)).hom ≫
      ((MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcArrow.{u}) _ Z).symm
        (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (pullback p_G b)) Q_1).symm
          (MarkedSSet.coefficientPointProbeHomEquiv (pullback p_G b) _ qFib))).left.hom at hFam
    rw [hAdjEq, coefficientOverHomEquiv_symm_precomp] at hFam
    rw [hFam]
    change (iFib ▷ (Δ[1] : SSet.{u + 2})) ≫ (G ◁ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫ gFam.left.hom =
      (β_ (pullback p_G b) (Δ[1] : SSet.{u + 2})).hom ≫
        ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ pullback p_G b) ≫
        (β_ (catInfinity.lift qcArrow.{u}) (pullback p_G b)).hom ≫
        (iFib ▷ catInfinity.lift qcArrow.{u}) ≫ gFam.left.hom
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
  -- Step 3: Cone homotopy `K_t` and inner-anodyne 2-simplex lift `Θ : G ⊗ Δ[2] ⟶ L.obj (Fun(Δ¹, X))`.
  obtain ⟨K_t, hKt0, hKt1⟩ := exists_finalConeHomotopy hX ht₀
  let P := horn₂₁.isPushout.map (tensorLeft G)
  have hCommon : (G ◁ stdSimplex.δ (0 : Fin 2)) ≫ ev_G =
      (G ◁ stdSimplex.δ (1 : Fin 2)) ≫ ((p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀) := by
    have h0 : G ◁ stdSimplex.δ (0 : Fin 2) = fst G (Δ[0] : SSet.{u + 2}) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp only [SSet.ι₁, Category.assoc, whiskerLeft_snd, lift_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have h1 : G ◁ stdSimplex.δ (1 : Fin 2) = fst G (Δ[0] : SSet.{u + 2}) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp only [SSet.ι₀, Category.assoc, whiskerLeft_snd, lift_snd, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [h0, h1, Category.assoc, Category.assoc, hevG_ι₁, ← Category.assoc SSet.ι₀ (p_G ▷ _)]
    have hι0P : SSet.ι₀ ≫ (p_G ▷ (Δ[1] : SSet.{u + 2})) = p_G ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
    rw [hι0P, Category.assoc p_G, ← Category.assoc SSet.ι₀ K_t, hKt0, Category.id_comp]
  let H_Θ := P.desc ev_G ((p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀) hCommon
  have hH2 : (G ◁ horn₂₁.ι₀₁) ≫ H_Θ = ev_G := P.inl_desc _ _ _
  have hH0 : (G ◁ horn₂₁.ι₁₂) ≫ H_Θ = (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀ := P.inr_desc _ _ _
  let b_Θ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶ S :=
    (G ◁ stdSimplex.σ (0 : Fin 2)) ≫ (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t
  have hSq_Θ : CommSq H_Θ (G ◁ (horn.{u + 2} 2 1).ι) (L.map (targetEval X)) b_Θ := by
    constructor
    have hδ2 : horn₂₁.ι₀₁.{u + 2} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
    have hδ0 : horn₂₁.ι₁₂.{u + 2} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
    apply P.hom_ext
    · change (G ◁ horn₂₁.ι₀₁) ≫ H_Θ ≫ L.map (targetEval X) =
        (G ◁ horn₂₁.ι₀₁) ≫ (G ◁ (horn 2 1).ι) ≫ b_Θ
      rw [← Category.assoc, hH2, hevG_proj, ← Category.assoc (G ◁ horn₂₁.ι₀₁),
        ← MonoidalCategory.whiskerLeft_comp]
      dsimp only [b_Θ]
      rw [hδ2, ← Category.assoc (G ◁ stdSimplex.δ (2 : Fin 3)), ← MonoidalCategory.whiskerLeft_comp]
      have hComp0 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro j
        change (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)).toOrderHom (x.down.toOrderHom j) = 0
        generalize x.down.toOrderHom j = k; fin_cases k <;> rfl
      rw [hComp0]
      have hL : (G ◁ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ (p_G ▷ (Δ[1] : SSet.{u + 2})) =
          fst G (Δ[1] : SSet.{u + 2}) ≫ p_G ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
      rw [← Category.assoc (G ◁ _), hL, Category.assoc, Category.assoc, hKt0, Category.comp_id]
    · change (G ◁ horn₂₁.ι₁₂) ≫ H_Θ ≫ L.map (targetEval X) =
        (G ◁ horn₂₁.ι₁₂) ≫ (G ◁ (horn 2 1).ι) ≫ b_Θ
      rw [← Category.assoc, hH0, Category.assoc, Category.assoc, hs₀_proj, Category.comp_id,
        ← Category.assoc (G ◁ horn₂₁.ι₁₂), ← MonoidalCategory.whiskerLeft_comp]
      dsimp only [b_Θ]
      rw [hδ0, ← Category.assoc (G ◁ stdSimplex.δ (0 : Fin 3)), ← MonoidalCategory.whiskerLeft_comp]
      have hCompId : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 2}) := by
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = _
        have hEq : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by decide
        rw [← stdSimplex.map_comp, hEq, CategoryTheory.Functor.map_id]
      rw [hCompId, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hi_Θ : innerAnodyneExtensions (G ◁ (horn.{u + 2} 2 1).ι) :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).whiskerLeft G
  have hInnerL : InnerFibration (L.map (targetEval X)) := hpL.innerFibration
  obtain ⟨lΘ⟩ := ((hi_Θ (L.map (targetEval X)) (mem_innerFibrations _)).sq_hasLift hSq_Θ).exists_lift
  let Θ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) := lΘ.l
  have hΘ_proj : Θ ≫ L.map (targetEval X) = b_Θ := lΘ.fac_right
  have hΘ_2 : (G ◁ stdSimplex.δ (2 : Fin 3)) ≫ Θ = ev_G := by
    have hδ2 : horn₂₁.ι₀₁.{u + 2} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
    rw [← hδ2, MonoidalCategory.whiskerLeft_comp, Category.assoc, lΘ.fac_left, hH2]
  have hΘ_0 : (G ◁ stdSimplex.δ (0 : Fin 3)) ≫ Θ = (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀ := by
    have hδ0 : horn₂₁.ι₁₂.{u + 2} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
    rw [← hδ0, MonoidalCategory.whiskerLeft_comp, Category.assoc, lΘ.fac_left, hH0]
  -- Step 4: Construct `E_G0`, `Φ_02`, prove `IsIso (homMk e_EG0)` pointwise, and build `Ψ` and `H_Ψ`.
  let W'_L : S _⦋0⦌ := (L.map (arrowEndpoint X 0)).app (op ⦋0⦌) (s₀.app (op ⦋0⦌) (ULift.up t₀))
  let E_G0 : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ S :=
    (β_ G (Δ[1] : SSet.{u + 2})).hom ≫ MonoidalClosed.uncurry (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X)
  let Φ_02 : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ S :=
    (G ◁ stdSimplex.δ (1 : Fin 3)) ≫ Θ ≫ L.map (arrowEndpoint X 0)
  let p'_G : G ⟶ S := SSet.ι₀ ≫ ev_G ≫ L.map (arrowEndpoint X 0)
  have hEG0_0 : SSet.ι₀ ≫ E_G0 = p'_G := by
    dsimp only [E_G0, p'_G]
    rw [← Category.assoc]
    have h : (SSet.ι₀ ≫ (β_ G (Δ[1] : SSet.{u + 2})).hom) ≫
        uncurry (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X) =
        (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X) ≫ arrowEndpoint S 0 := by
      change _ = _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) S
      rw [comp_evalAtVertex]; congr 1
    rw [h, Category.assoc, Category.assoc, uliftArrowToS_comp_arrowEndpoint]
  have hEG0_1 : SSet.ι₁ ≫ E_G0 = p_G := by
    dsimp only [E_G0]
    rw [← Category.assoc]
    have h : (SSet.ι₁ ≫ (β_ G (Δ[1] : SSet.{u + 2})).hom) ≫
        uncurry (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X) =
        (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X) ≫ arrowEndpoint S 1 := by
      change _ = _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) S
      rw [comp_evalAtVertex]; congr 1
    rw [h, Category.assoc, Category.assoc, uliftArrowToS_comp_arrowEndpoint]
    change SSet.ι₀ ≫ ev_G ≫ L.map (targetEval X) = p_G
    rw [hevG_proj, SSet.ι₀_fst_assoc]
  have hΦ02_0 : SSet.ι₀ ≫ Φ_02 = p'_G := by
    dsimp only [Φ_02, p'_G]
    have h0 : SSet.ι₀ ≫ (G ◁ stdSimplex.δ (1 : Fin 3)) = SSet.ι₀ ≫ (G ◁ stdSimplex.δ (2 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp only [SSet.ι₀, Category.assoc, lift_snd_assoc, whiskerLeft_snd]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro j; rfl
    rw [← Category.assoc, h0, Category.assoc SSet.ι₀, ← Category.assoc (G ◁ stdSimplex.δ (2 : Fin 3)), hΘ_2]
  have hΦ02_1 : SSet.ι₁ ≫ Φ_02 = SSet.const W'_L := by
    dsimp only [Φ_02, W'_L]
    have h1 : SSet.ι₁ ≫ (G ◁ stdSimplex.δ (1 : Fin 3)) = SSet.ι₁ ≫ (G ◁ stdSimplex.δ (0 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp only [SSet.ι₁, Category.assoc, lift_snd_assoc, whiskerLeft_snd]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro j; rfl
    rw [← Category.assoc, h1, Category.assoc SSet.ι₁, ← Category.assoc (G ◁ stdSimplex.δ (0 : Fin 3)), hΘ_0]
    have hι1P : SSet.ι₁ ≫ (p_G ▷ (Δ[1] : SSet.{u + 2})) = p_G ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
    calc (SSet.ι₁ ≫ p_G ▷ (Δ[1] : SSet.{u + 2}) ≫ K_t ≫ s₀) ≫ L.map (arrowEndpoint X 0)
      _ = ((SSet.ι₁ ≫ p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀) ≫ L.map (arrowEndpoint X 0) := by
          simp only [Category.assoc]
      _ = ((p_G ≫ SSet.ι₁) ≫ K_t ≫ s₀) ≫ L.map (arrowEndpoint X 0) :=
          congrArg (fun k ↦ (k ≫ K_t ≫ s₀) ≫ L.map (arrowEndpoint X 0)) hι1P
      _ = p_G ≫ ((SSet.ι₁ ≫ K_t) ≫ s₀) ≫ L.map (arrowEndpoint X 0) := by simp only [Category.assoc]
      _ = p_G ≫ (SSet.const (ULift.up t₀) ≫ s₀) ≫ L.map (arrowEndpoint X 0) :=
          congrArg (fun k ↦ p_G ≫ (k ≫ s₀) ≫ L.map (arrowEndpoint X 0)) hKt1
      _ = SSet.const W'_L := by
          rw [SSet.const_comp, SSet.const_comp, SSet.comp_const]
  -- Every vertex `g : G _⦋0⦌` sends `E_G0` to an equivalence in `S`, by `P_G` + `isFinal_fixedTargetArrowFiber_iff_isIso`.
  have hEG0_ptIso (g : G _⦋0⦌) :
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const g) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ E_G0)))) := by
    let v : S _⦋0⦌ := p_G.app (op ⦋0⦌) g
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    have hg_mem : P_G ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) g) := by
      have hv0 := (mem_componentSubcomplex_iff.1 g.2) 0
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
      rw [hid, op_id, G_raw.map_id] at hv0; exact hv0
    -- Identify `(coefficientPointPullback b Z).left.obj` with `fixedTargetArrowFiber b` via `uliftArrowIso X`.
    have hArrComm : (uliftArrowIso X).hom ≫ arrowEndpoint S 1 = Z.hom.hom ≫ 𝟙 S := by
      change uliftArrowToS X ≫ arrowEndpoint S 1 = L.map (targetEval X) ≫ 𝟙 S
      rw [uliftArrowToS_comp_arrowEndpoint, Category.comp_id]
    have hArrCommInv : (uliftArrowIso X).inv ≫ Z.hom.hom = arrowEndpoint S 1 ≫ 𝟙 S := by
      rw [Iso.inv_comp_eq, Category.comp_id, hArrComm, Category.comp_id]
    let ePull : pullback Z.hom.hom b ≅ fixedTargetArrowFiber b :=
      { hom := pullback.map Z.hom.hom b (arrowEndpoint S 1) b (uliftArrowIso X).hom (𝟙 _) (𝟙 _) hArrComm (by simp)
        inv := pullback.map (arrowEndpoint S 1) b Z.hom.hom b (uliftArrowIso X).inv (𝟙 _) (𝟙 _) hArrCommInv.symm (by simp)
        hom_inv_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
              Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
              Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
    let eZFib : (MarkedSSet.coefficientPointPullback b Z).left.obj ≅ fixedTargetArrowFiber b :=
      ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map MarkedSSet.forget).isoPullback ≪≫ ePull
    have : (MarkedSSet.coefficientPointPullback b Z).left.obj.Quasicategory :=
      MarkedSSet.quasicategory_marked_overPoint _ (MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ)
    have : (fixedTargetArrowFiber b).Quasicategory := quasicategory_of_iso eZFib.symm
    let q₀ : (pullback Q_0.hom b) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift
        (SSet.yonedaEquiv.symm ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) g) ≫
          pullback.snd s d₀.left ≫ d₁.left) (𝟙 _)
        (by
          rw [Category.assoc, Category.assoc]
          have hW1 : d₁.left ≫ Q_0.hom = Q_1.hom := Over.w d₁
          have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
          rw [hW1, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
            Category.assoc, hs, Category.comp_id, Category.id_comp, SSet.yonedaEquiv_symm_comp,
            SSet.yonedaEquiv_symm_zero]; rfl))
    have hFinV : IsFinal (MarkedSSet.coefficientPointPullback b Z).left.obj (vertexOfQ0Fiber Z hZ v q₀) := hg_mem
    let aFib : (fixedTargetArrowFiber b) _⦋0⦌ := eZFib.hom.app (op ⦋0⦌) (vertexOfQ0Fiber Z hZ v q₀)
    have hFinFib : IsFinal (fixedTargetArrowFiber b) aFib :=
      (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso eZFib.hom) _).1 hFinV
    have hIsoFib : IsIso (homMk (Edge.mk' (fixedTargetArrowSimplex aFib))) :=
      (isFinal_fixedTargetArrowFiber_iff_isIso aFib).1 hFinFib
    -- Show `fixedTargetArrowSimplex aFib = SSet.yonedaEquiv (lift (SSet.const g) (𝟙 Δ[1]) ≫ E_G0)`!
    have hSimpEq : fixedTargetArrowSimplex aFib =
        SSet.yonedaEquiv (lift (SSet.const g) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ E_G0) := by
      -- First compare `aFib` projected to `(ihom Δ[1]).obj S` with `(SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X)(g)`.
      have hArrEq : (pullback.fst (arrowEndpoint S 1) b).app (op ⦋0⦌) aFib =
          (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X).app (op ⦋0⦌) g := by
        have hFst : eZFib.hom ≫ pullback.fst (arrowEndpoint S 1) b =
            (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom ≫ uliftArrowToS X := by
          dsimp only [eZFib, ePull]
          rw [Iso.trans_hom, Category.assoc, pullback.lift_fst]
          have h1 : (((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map
              MarkedSSet.forget).isoPullback.hom ≫ pullback.fst Z.hom.hom b) =
              (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom :=
            ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map
              MarkedSSet.forget).isoPullback_hom_fst
          rw [← Category.assoc, h1]; rfl
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hFst (op ⦋0⦌)) (vertexOfQ0Fiber Z hZ v q₀)
        refine h1.trans (congrArg ((uliftArrowToS X).app (op ⦋0⦌)) ?_)
        -- Compare `(pullback.fst Z.hom (sharp.map b)).hom (vertexOfQ0Fiber Z hZ v q₀)` with `(SSet.ι₀ ≫ ev_G) g`
        -- using `MarkedSSet.coefficientVertexCoreIso_family` and `coefficientRestrictionMap_family` at `δ 1`!
        have hFam0 := MarkedSSet.coefficientVertexCoreIso_family (catInfinity.lift qcPoint.{u}) Z hZ b
          (SSet.yonedaEquiv.symm q₀)
        have hAdj0 : (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (Δ[0] : SSet.{u + 2}))
              Q_0).symm
              (MarkedSSet.coefficientPointProbeHomEquiv (Δ[0] : SSet.{u + 2}) _ (SSet.yonedaEquiv.symm q₀))) =
            (Over.homMk (SSet.const g) (by rw [SSet.const_comp]; rfl) :
              Over.mk (𝟙 (Δ[0] : SSet.{u + 2}) ≫ b) ⟶ Over.mk p_G) ≫ gQ1 ≫ d₁ := by
          rw [(Over.mapPullbackAdj b).homEquiv_counit]
          apply Over.OverMorphism.ext
          change SSet.yonedaEquiv.symm q₀ ≫ pullback.fst Q_0.hom b =
            SSet.const g ≫ ((componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left) ≫ d₁.left
          dsimp only [q₀]; rw [Equiv.symm_apply_apply, pullback.lift_fst,
            SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.const_comp]; rfl
        change _ = (β_ (catInfinity.lift qcPoint.{u}) (Δ[0] : SSet.{u + 2})).hom ≫
          ((MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) _ Z).symm
            (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (Δ[0] : SSet.{u + 2})) Q_0).symm
              (MarkedSSet.coefficientPointProbeHomEquiv (Δ[0] : SSet.{u + 2}) _ (SSet.yonedaEquiv.symm q₀)))).left.hom at hFam0
        rw [hAdj0, ← Category.assoc, coefficientOverHomEquiv_symm_precomp, Category.assoc,
          coefficientRestrictionMap_family] at hFam0
        have hApp0 := ConcreteCategory.congr_hom (NatTrans.congr_app hFam0 (op ⦋0⦌))
          (⟨pt0, stdSimplex.obj₀Equiv.symm 0⟩ :
            ((catInfinity.lift qcPoint.{u}) ⊗ (Δ[0] : SSet.{u + 2})) _⦋0⦌)
        refine hApp0.trans ?_
        have hLhs0 : ((β_ (catInfinity.lift qcPoint.{u}) (Δ[0] : SSet.{u + 2})).hom ≫
            (MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map
              (Over.homMk (SSet.const g) (by rw [SSet.const_comp]; rfl) :
                Over.mk (𝟙 (Δ[0] : SSet.{u + 2}) ≫ b) ⟶ Over.mk p_G)) (𝟙 _) ≫
              MarkedSSet.diagramParameterMap (𝟙 _)
                (MarkedSSet.flat.map (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1))) ≫
              gFam).left.hom).app (op ⦋0⦌)
            (⟨pt0, stdSimplex.obj₀Equiv.symm 0⟩ :
              ((catInfinity.lift qcPoint.{u}) ⊗ (Δ[0] : SSet.{u + 2})) _⦋0⦌) =
            gFam.left.hom.app (op ⦋0⦌) (g, (L.map (stdSimplex.δ (1 : Fin 2))).app (op ⦋0⦌) pt0) := by
          change gFam.left.hom.app (op ⦋0⦌)
            ((SSet.const g : (Δ[0] : SSet.{u + 2}) ⟶ G).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0),
              (L.map (stdSimplex.δ (1 : Fin 2))).app (op ⦋0⦌) pt0) = _
          rw [show (SSet.const g : (Δ[0] : SSet.{u + 2}) ⟶ G).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = g from
            SSet.yonedaEquiv_const g]
        refine hLhs0.trans ?_
        change gFam.left.hom.app (op ⦋0⦌) (g, (L.map (stdSimplex.δ (1 : Fin 2))).app (op ⦋0⦌) pt0) =
          gFam.left.hom.app (op ⦋0⦌) (g, (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        congr 2
      dsimp only [fixedTargetArrowSimplex, E_G0]
      congr 1
      have hY : SSet.yonedaEquiv.symm aFib ≫ pullback.fst (arrowEndpoint S 1) b =
          SSet.const g ≫ SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X := by
        rw [SSet.yonedaEquiv_symm_comp, hArrEq, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
      rw [hY, uncurry_natural_left, ← Category.assoc, ← Category.assoc (lift (SSet.const g) _)]
      congr 1
    exact isIso_homMk_of_edge_eq (Edge.mk' (fixedTargetArrowSimplex aFib)) _ hSimpEq hIsoFib
  -- Build the edges in `(ihom G).obj S` and apply `PointwiseIsomorphisms.isIso_homMk_iff`.
  let Q := (ihom G).obj S
  have : Q.Quasicategory := inferInstance
  let v_p' : Q _⦋0⦌ := (functorSimplicialSetVertexEquiv G S).symm p'_G
  let v_p : Q _⦋0⦌ := (functorSimplicialSetVertexEquiv G S).symm p_G
  let v_W' : Q _⦋0⦌ := (functorSimplicialSetVertexEquiv G S).symm (SSet.const W'_L)
  have hEndpoint (H : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ S) (i : Fin 2) :
      Q.δ i (SSet.yonedaEquiv (curry H)) =
        (functorSimplicialSetVertexEquiv G S).symm
          (lift (𝟙 G) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ H) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functionSpaceVertexEquiv_eq_yoneda_curry_fst]
    have hδ : stdSimplex.δ.{u + 2} i = SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
      fin_cases i
      · exact stdSimplex.δ_zero_eq_const
      · exact stdSimplex.δ_one_eq_const
    apply congrArg SSet.yonedaEquiv
    rw [hδ, ← curry_natural_left, ← Category.assoc]
    apply congrArg curry
    apply congrArg (· ≫ H)
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  let e_EG0 : Edge v_p' v_p :=
    Edge.mk (SSet.yonedaEquiv (curry E_G0))
      ((hEndpoint E_G0 1).trans (congrArg (functorSimplicialSetVertexEquiv G S).symm hEG0_0))
      ((hEndpoint E_G0 0).trans (congrArg (functorSimplicialSetVertexEquiv G S).symm hEG0_1))
  let e_Φ02 : Edge v_p' v_W' :=
    Edge.mk (SSet.yonedaEquiv (curry Φ_02))
      ((hEndpoint Φ_02 1).trans (congrArg (functorSimplicialSetVertexEquiv G S).symm hΦ02_0))
      ((hEndpoint Φ_02 0).trans (congrArg (functorSimplicialSetVertexEquiv G S).symm hΦ02_1))
  have hIso_EG0 : IsIso (homMk e_EG0) := by
    have hIsoMk' : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (curry E_G0)))) := by
      rw [PointwiseIsomorphisms.isIso_homMk_iff]
      intro g
      have hEv : curry E_G0 ≫ PointwiseIsomorphisms.evaluation G S g =
          lift (SSet.const g) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ E_G0 := by
        dsimp only [PointwiseIsomorphisms.evaluation]
        rw [comp_lift_assoc, Category.comp_id, SSet.comp_const,
          show lift (SSet.const g) (curry E_G0) = lift (SSet.const g) (𝟙 _) ≫ (G ◁ curry E_G0) by
            rw [CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp],
          Category.assoc, whiskerLeft_curry_ihom_ev_app]
      have hedge : ((Edge.mk' (SSet.yonedaEquiv (curry E_G0))).map
          (PointwiseIsomorphisms.evaluation G S g)).edge =
          SSet.yonedaEquiv (lift (SSet.const g) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ E_G0) := by
        rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hEv]
      exact isIso_homMk_of_edge_eq
        (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const g) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ E_G0)))
        ((Edge.mk' (SSet.yonedaEquiv (curry E_G0))).map (PointwiseIsomorphisms.evaluation G S g))
        hedge.symm (hEG0_ptIso g)
    exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (curry E_G0))) e_EG0 rfl hIsoMk'
  obtain ⟨e_Ψ, he_Ψ⟩ := exists_edge_of_homotopyCategory_hom (inv (homMk e_EG0) ≫ homMk e_Φ02)
  have hCompEq : homMk e_EG0 ≫ homMk e_Ψ = homMk e_Φ02 := by
    rw [he_Ψ, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  obtain ⟨cΨ⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hCompEq
  let H_Ψ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶ S := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm cΨ.simplex)
  let Ψ_cyl : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ S := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e_Ψ.edge)
  have hΨ_cyl0 : SSet.ι₀ ≫ Ψ_cyl = p_G := by
    have h := (functorSimplicialSetVertexEquiv G S).symm.injective
      ((hEndpoint Ψ_cyl 1).symm.trans (by
        have hY : curry Ψ_cyl = SSet.yonedaEquiv.symm e_Ψ.edge := curry_uncurry _
        rw [hY, Equiv.apply_symm_apply]; exact e_Ψ.src_eq))
    exact h
  have hΨ_cyl1 : SSet.ι₁ ≫ Ψ_cyl = SSet.const W'_L := by
    have h := (functorSimplicialSetVertexEquiv G S).symm.injective
      ((hEndpoint Ψ_cyl 0).symm.trans (by
        have hY : curry Ψ_cyl = SSet.yonedaEquiv.symm e_Ψ.edge := curry_uncurry _
        rw [hY, Equiv.apply_symm_apply]; exact e_Ψ.tgt_eq))
    exact h
  let Ψ_arr : G ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj S := curry ((β_ (Δ[1] : SSet.{u + 2}) G).hom ≫ Ψ_cyl)
  have hΨ_arr0 : Ψ_arr ≫ arrowEndpoint S 0 = p_G := by
    change Ψ_arr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) S = p_G
    rw [comp_evalAtVertex]; dsimp only [Ψ_arr]; rw [uncurry_curry, ← Category.assoc]
    have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 G) ≫
        (β_ (Δ[1] : SSet.{u + 2}) G).hom = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [h, hΨ_cyl0]
  have hΨ_arr1 : Ψ_arr ≫ arrowEndpoint S 1 = SSet.const W'_L := by
    change Ψ_arr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) S = SSet.const W'_L
    rw [comp_evalAtVertex]; dsimp only [Ψ_arr]; rw [uncurry_curry, ← Category.assoc]
    have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 G) ≫
        (β_ (Δ[1] : SSet.{u + 2}) G).hom = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [h, hΨ_cyl1]
  let Ψ : G ⟶ fixedTargetArrowFiber (SSet.const W'_L : (Δ[0] : SSet.{u + 2}) ⟶ S) :=
    pullback.lift Ψ_arr (stdSimplex.isTerminalObj₀.from G) (by rw [hΨ_arr1, SSet.comp_const])
  have hH_face (k : Fin 3) :
      (G ◁ stdSimplex.δ k) ≫ H_Ψ =
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (Q.δ k cΨ.simplex)) := by
    dsimp only [H_Ψ]
    rw [← uncurry_natural_left]
    congr 1
  have hH2_eq : (G ◁ stdSimplex.δ (2 : Fin 3)) ≫ H_Ψ = E_G0 := by
    rw [hH_face 2, cΨ.d₂]; exact uncurry_curry E_G0
  refine ⟨s₀, ev_G, K_t, Θ, Ψ, H_Ψ, hs₀_proj, hs₀_cart, hs₀_vert, hevG_proj, hevG_ι₁, hevG_fib,
    hKt0, hKt1, hΘ_proj, hΘ_2, hΘ_0, ?_, hH2_eq, ?_, ?_, rfl, fun g ↦ by rw [hH2_eq]; exact hEG0_ptIso g⟩
  · dsimp only [Ψ, arrowTargetPullbackSource]; rw [pullback.lift_fst_assoc, hΨ_arr0]
  · rw [hH_face 0, cΨ.d₀]
    dsimp only [Ψ, Ψ_arr, Ψ_cyl]
    rw [pullback.lift_fst, uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  · rw [hH_face 1, cΨ.d₁]; exact uncurry_curry Φ_02


private theorem evaluatedLabel_sliceClassifier_ulift {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    let S := sliceBase X
    let χCat := sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι
    let p : S ⟶ (largeCatInfinity.{u}).op :=
      (SSet.opFunctorCompOpFunctorIso.app S).inv ≫ SSet.opFunctor.map χCat
    evaluatedLabel p (ULift.up U) = op (partAC hX U) := by
  intro S χCat p
  have hT := coherentTranspose_vertex (ambientClassifierLabel p) (ULift.up U)
  have hBase : (coherentRealizationAdjunction.homEquiv S _) (ambientClassifierLabel p) =
      p ≫ catInfinity.oppositeIso.{u + 1}.hom :=
    Equiv.apply_symm_apply _ _
  rw [hBase, pAmb_app_ulift hX U] at hT
  exact (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).symm.injective hT.symm

set_option maxHeartbeats 1200000 in
private theorem step3dA_final_eq {X : SSet.{u + 1}} (C_U : SmallQuasicategory.{u + 1})
    (Z_U : SSet.{u + 2}) [Z_U.Quasicategory] [C_U.1.Quasicategory]
    (d_U : catInfinity.lift C_U ⟶ Z_U)
    (p_U : X ⟶ C_U.1) (U' : X _⦋0⦌) {o_U : C_U.1 _⦋0⦌}
    (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U'))
    (f_w0 : qcArrow.{u}.1 ⟶ C_U.1)
    (θ_P : mapHomotopyCategory (SSet.uliftFunctor.{u + 2, u + 1}.map p_U) ≅
      mapHomotopyCategory (SSet.uliftFunctor.{u + 2, u + 1}.map p_U))
    (h_w0 : mapHomotopyCategory (SSet.uliftFunctor.{u + 2, u + 1}.map f_w0) ≅
      mapHomotopyCategory (SSet.uliftFunctor.{u + 2, u + 1}.map (SSet.yonedaEquiv.symm δ_U.edge)))
    (u_C : (catInfinity.lift C_U) _⦋0⦌)
    (e_D : Edge u_C ((SSet.uliftFunctor.{u + 2, u + 1}.map f_w0).app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 1))))
    (e_U : Edge u_C ((SSet.uliftFunctor.{u + 2, u + 1}.map p_U).app (op ⦋0⦌) (ULift.up U')))
    (sq_K : (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ Z_U)
    (hLB : Z_U.δ (0 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq_K))).edge =
      Z_U.δ (1 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K))).edge)
    (hTR : Z_U.δ (0 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K))).edge =
      Z_U.δ (1 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq_K))).edge)
    (hLT : Z_U.δ (1 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq_K))).edge =
      Z_U.δ (1 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K))).edge)
    (hBR : Z_U.δ (0 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K))).edge =
      Z_U.δ (0 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq_K))).edge)
    (hSqK : homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq_K))) ≫
      eqToHom (congrArg HomotopyCategory.mk hLB) ≫
      homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K))) =
      eqToHom (congrArg HomotopyCategory.mk hLT) ≫
      homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K))) ≫
      eqToHom (congrArg HomotopyCategory.mk hTR) ≫
      homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq_K))) ≫
      eqToHom (congrArg HomotopyCategory.mk hBR.symm))
    (hTop_iso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K)))))
    (hBot_src_eq : Z_U.δ (1 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K))).edge =
      d_U.app (op ⦋0⦌) u_C)
    (hBot_tgt_eq : Z_U.δ (0 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K))).edge =
      d_U.app (op ⦋0⦌) ((SSet.uliftFunctor.{u + 2, u + 1}.map f_w0).app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 1))))
    (hBot_hom : homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K))) =
      eqToHom (congrArg HomotopyCategory.mk hBot_src_eq) ≫
      (mapHomotopyCategory d_U).map (homMk e_D) ≫
      eqToHom (congrArg HomotopyCategory.mk hBot_tgt_eq.symm))
    (hRight_eq : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq_K =
      (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 2, u + 1}.map f_w0 ≫ d_U)
    (hSqPoset : homMk e_D ≫ h_w0.hom.app (HomotopyCategory.mk (ULift.up (stdSimplex.obj₀Equiv.symm 1))) ≫
        eqToHom (congrArg (fun z : C_U.1 _⦋0⦌ ↦
            HomotopyCategory.mk (X := catInfinity.lift C_U) (ULift.up.{u + 2, u + 1} z)) (by
          change (SSet.yonedaEquiv.symm δ_U.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
            p_U.app (op ⦋0⦌) U'
          have h0 := (edge_map_src_tgt (𝟙 C_U.1) δ_U).2
          simpa only [Category.comp_id, NatTrans.id_app, types_id_apply] using h0)) =
      homMk e_U ≫ θ_P.hom.app (HomotopyCategory.mk (ULift.up U'))) :
    let left_K := Edge.mk' (SSet.yonedaEquiv
      (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq_K))
    let a_g0 : Z_U _⦋0⦌ := Z_U.δ (1 : Fin 2) left_K.edge
    let e_evG : Edge a_g0 (d_U.app (op ⦋0⦌) u_C) := ⟨left_K.edge, rfl, hLB.trans hBot_src_eq⟩
    ∃ iso_k0 : HomotopyCategory.mk a_g0 ≅ HomotopyCategory.mk (d_U.app (op ⦋0⦌) (ULift.up o_U)),
      homMk e_evG ≫ (mapHomotopyCategory d_U).map (homMk e_U ≫ θ_P.hom.app (HomotopyCategory.mk (ULift.up U'))) =
        iso_k0.hom ≫ (mapHomotopyCategory d_U).map (homMk (edgeULiftUp δ_U)) := by
  intro left_K a_g0 e_evG
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let bot_K := Edge.mk' (SSet.yonedaEquiv
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K))
  let top_K := Edge.mk' (SSet.yonedaEquiv
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K))
  let right_K := Edge.mk' (SSet.yonedaEquiv
    (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq_K))
  have : (catInfinity.lift C_U).Quasicategory := (quasicategory_ulift_iff C_U.1).2 inferInstance
  let e01 : Edge (ULift.up (stdSimplex.obj₀Equiv.symm 0) : (catInfinity.lift qcArrow.{u}) _⦋0⦌)
      (ULift.up (stdSimplex.obj₀Equiv.symm 1)) :=
    Edge.mk (SSet.yonedaEquiv (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv)
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]; apply ULift.ext; apply stdSimplex.ext; intro j; fin_cases j; rfl)
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]; apply ULift.ext; apply stdSimplex.ext; intro j; fin_cases j; rfl)
  have hEdgeR : right_K.edge = ((e01.map (L.map f_w0)).map d_U).edge := by
    dsimp only [right_K]
    rw [Edge.mk'_edge, hRight_eq, Edge.map_edge, Edge.map_edge,
      show e01.edge = SSet.yonedaEquiv (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv from rfl,
      ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc]
  have hRight_src_eq : Z_U.δ (1 : Fin 2) right_K.edge =
      d_U.app (op ⦋0⦌) ((L.map f_w0).app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0))) := by
    rw [hEdgeR]; exact ((e01.map (L.map f_w0)).map d_U).src_eq
  have hRight_tgt_eq : Z_U.δ (0 : Fin 2) right_K.edge =
      d_U.app (op ⦋0⦌) ((L.map f_w0).app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 1))) := by
    rw [hEdgeR]; exact ((e01.map (L.map f_w0)).map d_U).tgt_eq
  have hRight_hom : homMk right_K =
      eqToHom (congrArg HomotopyCategory.mk hRight_src_eq) ≫
      (mapHomotopyCategory d_U).map ((mapHomotopyCategory (L.map f_w0)).map (homMk e01)) ≫
      eqToHom (congrArg HomotopyCategory.mk hRight_tgt_eq.symm) := by
    have key : ∀ {x₁ y₁ x₂ y₂ : Z_U _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (f₁ : Edge x₁ y₁) (f₂ : Edge x₂ y₂), f₁.edge = f₂.edge →
        homMk f₁ = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk f₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
      rintro _ _ _ _ rfl rfl f₁ f₂ h; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact congrArg homMk (Edge.ext h)
    exact key hRight_src_eq hRight_tgt_eq right_K ((e01.map (L.map f_w0)).map d_U) hEdgeR
  have hNatW0 := h_w0.hom.naturality (homMk e01)
  have hSrc_δU : (L.map (SSet.yonedaEquiv.symm δ_U.edge)).app (op ⦋0⦌)
      (ULift.up (stdSimplex.obj₀Equiv.symm 0)) = ULift.up o_U := by
    apply ULift.ext
    have h1 := (edge_map_src_tgt (𝟙 C_U.1) δ_U).1
    simp only [Category.comp_id, NatTrans.id_app, types_id_apply] at h1
    exact h1
  have hTgt_δU : (L.map (SSet.yonedaEquiv.symm δ_U.edge)).app (op ⦋0⦌)
      (ULift.up (stdSimplex.obj₀Equiv.symm 1)) = (L.map p_U).app (op ⦋0⦌) (ULift.up U') := by
    apply ULift.ext
    have h0 := (edge_map_src_tgt (𝟙 C_U.1) δ_U).2
    simp only [Category.comp_id, NatTrans.id_app, types_id_apply] at h0
    exact h0
  have hδU_e01 : eqToHom (congrArg HomotopyCategory.mk hSrc_δU.symm) ≫
      (mapHomotopyCategory (L.map (SSet.yonedaEquiv.symm δ_U.edge))).map (homMk e01) ≫
      eqToHom (congrArg HomotopyCategory.mk hTgt_δU) = homMk (edgeULiftUp δ_U) := by
    have hEdge : (e01.map (L.map (SSet.yonedaEquiv.symm δ_U.edge))).edge = (edgeULiftUp δ_U).edge := by
      rw [Edge.map_edge,
        show e01.edge = SSet.yonedaEquiv (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv from rfl,
        ← SSet.yonedaEquiv_comp]
      apply ULift.ext; exact Equiv.apply_symm_apply SSet.yonedaEquiv δ_U.edge
    have key : ∀ {x₁ y₁ x₂ y₂ : (catInfinity.lift C_U) _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (f₁ : Edge x₁ y₁) (f₂ : Edge x₂ y₂), f₁.edge = f₂.edge →
        eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk f₁ ≫
          eqToHom (congrArg HomotopyCategory.mk hy) = homMk f₂ := by
      rintro _ _ _ _ rfl rfl f₁ f₂ h; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact congrArg homMk (Edge.ext h)
    exact key hSrc_δU hTgt_δU (e01.map (L.map (SSet.yonedaEquiv.symm δ_U.edge))) (edgeULiftUp δ_U) hEdge
  have he_evG_hom : homMk e_evG = homMk left_K ≫ eqToHom (congrArg HomotopyCategory.mk (hLB.trans hBot_src_eq)) := by
    have key : ∀ {x y₁ y₂ : Z_U _⦋0⦌} (hy : y₁ = y₂) (f₁ : Edge x y₁) (f₂ : Edge x y₂),
        f₁.edge = f₂.edge → homMk f₂ = homMk f₁ ≫ eqToHom (congrArg HomotopyCategory.mk hy) := by
      rintro _ _ _ rfl f₁ f₂ h; simp only [eqToHom_refl, Category.comp_id]; exact congrArg homMk (Edge.ext h.symm)
    exact key (hLB.trans hBot_src_eq) left_K e_evG rfl
  let k0_hom : HomotopyCategory.mk a_g0 ⟶ HomotopyCategory.mk (d_U.app (op ⦋0⦌) (ULift.up o_U)) :=
    eqToHom (congrArg HomotopyCategory.mk hLT) ≫ homMk top_K ≫
      eqToHom (congrArg HomotopyCategory.mk (hTR.trans hRight_src_eq)) ≫
      (mapHomotopyCategory d_U).map
        (h_w0.hom.app (HomotopyCategory.mk (ULift.up (stdSimplex.obj₀Equiv.symm 0))) ≫
          eqToHom (congrArg HomotopyCategory.mk hSrc_δU))
  have : IsIso k0_hom := inferInstance
  refine ⟨asIso k0_hom, ?_⟩
  rw [← hSqPoset, he_evG_hom]
  have hStep : homMk left_K ≫ eqToHom (congrArg HomotopyCategory.mk hLB) ≫
      (eqToHom (congrArg HomotopyCategory.mk hBot_src_eq) ≫
        (mapHomotopyCategory d_U).map (homMk e_D) ≫
        eqToHom (congrArg HomotopyCategory.mk hBot_tgt_eq.symm)) =
      eqToHom (congrArg HomotopyCategory.mk hLT) ≫ homMk top_K ≫
        eqToHom (congrArg HomotopyCategory.mk hTR) ≫
        (eqToHom (congrArg HomotopyCategory.mk hRight_src_eq) ≫
          (mapHomotopyCategory d_U).map ((mapHomotopyCategory (L.map f_w0)).map (homMk e01)) ≫
          eqToHom (congrArg HomotopyCategory.mk hRight_tgt_eq.symm)) ≫
        eqToHom (congrArg HomotopyCategory.mk hBR.symm) := by
    rw [← hBot_hom, ← hRight_hom]; exact hSqK
  have hStep2 := congrArg (fun m ↦ m ≫ eqToHom (congrArg HomotopyCategory.mk hBot_tgt_eq) ≫
    (mapHomotopyCategory d_U).map
      (h_w0.hom.app (HomotopyCategory.mk (ULift.up (stdSimplex.obj₀Equiv.symm 1))) ≫
        eqToHom (congrArg HomotopyCategory.mk hTgt_δU))) hStep
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← Functor.map_comp] at hStep2
  have hRhsEq : (mapHomotopyCategory (L.map f_w0)).map (homMk e01) ≫
      h_w0.hom.app (HomotopyCategory.mk (ULift.up (stdSimplex.obj₀Equiv.symm 1))) ≫
      eqToHom (congrArg HomotopyCategory.mk hTgt_δU) =
      h_w0.hom.app (HomotopyCategory.mk (ULift.up (stdSimplex.obj₀Equiv.symm 0))) ≫
      eqToHom (congrArg HomotopyCategory.mk hSrc_δU) ≫ homMk (edgeULiftUp δ_U) := by
    rw [← Category.assoc, hNatW0, Category.assoc, ← hδU_e01]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  rw [hRhsEq] at hStep2
  dsimp only [asIso_hom, k0_hom]
  simp only [Category.assoc, Functor.map_comp] at hStep2 ⊢
  exact hStep2

set_option maxHeartbeats 3000000 in
/-- **Step 3d-A (`ev_G_g0_square_from_K`):**
Restricts `K : P_D ⊗ coherentIso ⟶ Q_1.left` at `x_D0` along `coherentIso.hom` to a square
`sq_K : Δ[1] ⊗ Δ[1] ⟶ Z_U` in the fiber over `U`, identifies its 4 sides (`left = ev_G(g₀)`,
`bot = d_U(e_D)`, `right = d_U(f_w0)`, `top = iso` between two final objects of `Z_U`), and
combines with `sqPoset_hd0_comp_hw0_eq_ha2` to obtain:
`homMk e_evG ≫ d_U(homMk e_U ≫ θ_P.hom.app (mk (ULift.up U'))) = iso_k0.hom ≫ d_U(homMk (edgeULiftUp δ_U))`. -/
private theorem ev_G_g0_square_from_K {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (ho_U : IsFinal (partAC hX U).1 o_U)
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let S := sliceBase X
    let χCat := sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι
    let p : S ⟶ (largeCatInfinity.{u}).op :=
      (SSet.opFunctorCompOpFunctorIso.app S).inv ≫ SSet.opFunctor.map χCat
    let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let hpL : IsCartesianFibration (L.map (targetEval X)) :=
      isCartesianFibration_ulift (isCartesianFibration_targetEval hX)
    let Z : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.natural _ hpL) (L.map (targetEval X))
    let hZ : MarkedSSet.markedAnodyne.rlp Z.hom := MarkedSSet.rlp_markedAnodyne_naturalHom hpL
    let hpZ : CartesianFibrationClassifiedBy Z p :=
      (classifiesAsCartesian_iff_cartesianFibrationClassifiedBy (isCartesianFibration_targetEval hX) p).1
        (classifiesCartesianFibration_sliceClassifier hX)
    let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
    let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
    let d₀ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    let d₁ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    let δ₀ : qcPoint.{u}.1 ⟶ qcArrow.{u}.1 := stdSimplex.δ (0 : Fin 2)
    let q_U : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      edgePosetDiagram (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1)
    let q_D : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} := edgePosetDiagram δ₀
    let r_UX : simplicialOvercategory q_U ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject (partAX_qc hX))) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2))
        (edgePosetDiagram_δ_one (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1))
    let r_D0 : simplicialOvercategory q_D ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero δ₀)
    let r_D1 : simplicialOvercategory q_D ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one δ₀)
    let S_U := pullback r_UX (sliceOverXOp hX)
    let P_0_amb := pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb
    let P_1_amb := pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u}))) pAmb
    let P_D := pullback (simplicialOvercategoryProjection q_D) pAmb
    let r_D1_S : P_D ⟶ P_1_amb :=
      pullback.lift (pullback.fst _ _ ≫ r_D1) (pullback.snd _ _)
        (by rw [Category.assoc, simplicialOvercategoryRestrict_projection, pullback.condition])
    let m₀_amb : P_0_amb ⟶ Q_0.left :=
      (classifierOverAmbIso p qcPoint.{u}).hom.left ≫ (classifierCoefficientMap p Z hZ hpZ qcPoint.{u}).left
    let m₁_amb : P_1_amb ⟶ Q_1.left :=
      (classifierOverAmbIso p qcArrow.{u}).hom.left ≫ (classifierCoefficientMap p Z hZ hpZ qcArrow.{u}).left
    let b_U : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const (ULift.up U)
    let Z_U := (MarkedSSet.coefficientPointPullback b_U Z).left.obj
    ∀ (d_U : catInfinity.lift (partAC hX U) ⟶ Z_U)
      (_hd_U : d_U = eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
        (evaluatedLabel_sliceClassifier_ulift hX U).symm) ≫ dFib p Z hZ hpZ (ULift.up U))
      (f₀ : (componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)) _⦋0⦌)
      (x_Q : (simplicialOvercategory (partAQ hX U U' δ_U)) _⦋0⦌)
      (w₀ : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U)))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌)
      (_hf₀_xQ : (pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
        ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀) =
        (simplicialOvercategoryRestrict (nerveMap lPosetToSq.{u + 2}.monotone.functor) rfl).app (op ⦋0⦌) x_Q)
      (_hxQ_proj : (simplicialOvercategoryProjection (partAQ hX U U' δ_U)).app (op ⦋0⦌) x_Q =
        coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U)))
      (_hxQ_bot : overcategoryVertexEdgeMap ((simplicialOvercategoryRestrict
          (SSet.const (nerveEquiv.symm sqBot.{u + 2}))
          (by
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
            rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl) :
          simplicialOvercategory (partAQ hX U U' δ_U) ⟶
            simplicialOvercategory (SSet.const (coherentNerveVertex
              (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))))).app (op ⦋0⦌) x_Q) =
        SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))))
      (_hxQ_topRight : overcategoryVertexEdgeMap ((simplicialOvercategoryRestrict
          (SSet.const (nerveEquiv.symm sqTopRight.{u + 2}))
          (by
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
            rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl) :
          simplicialOvercategory (partAQ hX U U' δ_U) ⟶
            simplicialOvercategory (SSet.const (coherentNerveVertex
              (show ambientOppositeQuasicategories.{u + 1} from op (partAX_qc hX))))).app (op ⦋0⦌) x_Q) =
        edgePosetDiagram (A := partAX_qc hX) (B := partAC hX U) (partAp hX U))
      (_hw₀_xQ : (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))))).app
          (op ⦋0⦌) w₀ =
        (simplicialOvercategoryRestrict (SSet.const (nerveEquiv.symm sqBotLeft.{u + 2}))
          (by
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
            rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl) :
          simplicialOvercategory (partAQ hX U U' δ_U) ⟶
            simplicialOvercategory (SSet.const (coherentNerveVertex
              (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})))).app (op ⦋0⦌) x_Q)
      (σ_U : S ⟶ S_U)
      (H_D : simplicialOvercategory q_D ⊗ coherentIso.{u + 2} ⟶
          simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
      (hHD_proj : H_D ≫ simplicialOvercategoryProjection
          (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) =
          fst (simplicialOvercategory q_D) coherentIso.{u + 2} ≫ simplicialOvercategoryProjection q_D)
      (_hHD_0 : lift (𝟙 (simplicialOvercategory q_D)) (SSet.const coherentIso.x₀) ≫ H_D = r_D0)
      (_hHD_1 : lift (𝟙 (simplicialOvercategory q_D)) (SSet.const coherentIso.x₁) ≫ H_D = r_D1 ≫ (preAmb δ₀).left),
      let H_S : P_D ⊗ coherentIso.{u + 2} ⟶ P_0_amb :=
        pullback.lift
          ((pullback.fst (simplicialOvercategoryProjection q_D) pAmb ▷ coherentIso.{u + 2}) ≫ H_D)
          (fst P_D coherentIso.{u + 2} ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb)
          (by rw [Category.assoc, hHD_proj, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
      ∀ (K : P_D ⊗ coherentIso.{u + 2} ⟶ Q_1.left)
        (_hK_proj : K ≫ Q_1.hom =
          fst P_D coherentIso.{u + 2} ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb)
        (_hK_d0 : K ≫ d₀.left = H_S ≫ m₀_amb)
        (_hK_1 : coherentEndpoint P_D coherentIso.x₁ ≫ K = r_D1_S ≫ m₁_amb)
        (x_D0 : P_D _⦋0⦌)
        (_hxD0_snd : (pullback.snd (simplicialOvercategoryProjection q_D) pAmb).app (op ⦋0⦌) x_D0 = ULift.up U)
        (_hxD0_fst : (pullback.fst (simplicialOvercategoryProjection q_D) pAmb).app (op ⦋0⦌) x_D0 =
          (simplicialOvercategoryRestrict lPosetInclD (partAQL_comp_lPosetInclD hX U U' δ_U)).app (op ⦋0⦌)
            ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
              ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀)))
        (_hσU_xU : (pullback.fst r_UX (sliceOverXOp hX)).app (op ⦋0⦌) (σ_U.app (op ⦋0⦌) (ULift.up U)) =
          (simplicialOvercategoryRestrict lPosetInclU (partAQL_comp_lPosetInclU hX U U' δ_U)).app (op ⦋0⦌)
            ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
              ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀)))
        (_hxD0_rD1 : r_D1_S.app (op ⦋0⦌) x_D0 =
          SSet.yonedaEquiv (pullback.lift
            (SSet.yonedaEquiv.symm w₀ ≫ pullback.fst _ _) (SSet.const (ULift.up U))
            (by rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.const_comp, pAmb_app_ulift hX U]; rfl)))
        (e_K : (Δ[1] : SSet.{u + 2}) ⟶ pullback Q_1.hom b_U)
        (_he_K_fst : e_K ≫ pullback.fst Q_1.hom b_U =
          lift (SSet.const x_D0) (SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ K)
        (q₀_xD0 : (pullback Q_0.hom b_U) _⦋0⦌)
        (_hq₀_eq : (stdSimplex.δ (1 : Fin 2) ≫ e_K) ≫
          vertexFiberMap Q_1.hom Q_0.hom d₁.left (Over.w d₁) b_U = SSet.yonedaEquiv.symm q₀_xD0)
        (_hFin_q0 : IsFinal Z_U (vertexOfQ0Fiber Z hZ (ULift.up U) q₀_xD0)),
        let x_U : (simplicialOvercategory q_U) _⦋0⦌ :=
          (pullback.fst r_UX (sliceOverXOp hX)).app (op ⦋0⦌) (σ_U.app (op ⦋0⦌) (ULift.up U))
        let τ_U : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
          opTwoSimplex ((simplicialJoinStdIso.{u + 2} 0 1).inv ≫
            (simplicialOvercategoryHomEquiv q_U (Δ[0] : SSet.{u + 2}) (SSet.const x_U)).val)
        ∃ (θ_P : mapHomotopyCategory (L.map (partAp hX U)) ≅ mapHomotopyCategory (L.map (partAp hX U)))
          (h0_U : (SSet.yonedaEquiv τ_U).obj (thickObj 2 0) = qcPoint.{u})
          (h2_U : (SSet.yonedaEquiv τ_U).obj (thickObj 2 2) = partAC hX U)
          (u_C : (catInfinity.lift (partAC hX U)) _⦋0⦌)
          (e_U : Edge u_C ((L.map (partAp hX U)).app (op ⦋0⦌) (ULift.up U')))
          (a_g0 : Z_U _⦋0⦌)
          (e_evG : Edge a_g0 (d_U.app (op ⦋0⦌) u_C))
          (iso_k0 : HomotopyCategory.mk a_g0 ≅ HomotopyCategory.mk (d_U.app (op ⦋0⦌) (ULift.up o_U))),
          e_U.edge = (evalPointHom (partAC hX U)).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_U h0_U h2_U) ∧
          SSet.yonedaEquiv.symm e_evG.edge =
            lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
            ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[1] : SSet.{u + 2})) ≫
            MonoidalClosed.uncurry (e_K ≫
              (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b_U).hom ≫
              (equivalenceCore _).ι) ∧
          homMk e_evG ≫ (mapHomotopyCategory d_U).map (homMk e_U ≫ θ_P.hom.app (HomotopyCategory.mk (ULift.up U'))) =
            iso_k0.hom ≫ (mapHomotopyCategory d_U).map (homMk (edgeULiftUp δ_U)) := by
  intro L S χCat p pAmb hpL Z hZ hpZ Q_0 Q_1 d₀ d₁ δ₀ q_U q_D r_UX r_D0 r_D1 S_U
    P_0_amb P_1_amb P_D r_D1_S m₀_amb m₁_amb b_U Z_U d_U hd_U
    f₀ x_Q w₀ hf₀_xQ hxQ_proj hxQ_bot hxQ_topRight hw₀_xQ σ_U
    H_D hHD_proj hHD_0 hHD_1 H_S K _hK_proj hK_d0 hK_1 x_D0 hxD0_snd hxD0_fst hσU_xU
    hxD0_rD1 e_K he_K_fst q₀_xD0 hq₀_eq hFin_q0 x_U τ_U
  let C_U := partAC hX U
  have := C_U.2
  have : (catInfinity.lift C_U).Quasicategory := (quasicategory_ulift_iff C_U.1).2 inferInstance
  have : Z_U.Quasicategory :=
    MarkedSSet.quasicategory_marked_overPoint _ (MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ)
  have hLab_U : evaluatedLabel p (ULift.up U) = op (partAC hX U) :=
    evaluatedLabel_sliceClassifier_ulift hX U
  have hMonoZU : Mono (pullback.fst Z.hom (MarkedSSet.sharp.map b_U)).hom := by
    have : Mono b_U := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b_U)).map MarkedSSet.forget).mono_fst_of_mono
      (show Mono b_U from inferInstance)
  -- Identify `x_U` and `x_D` with the `SqPoset` restrictions of `x_Q`:
  have hResComp : ∀ {A B C : SSet.{u + 2}} {f : A ⟶ B} {g : B ⟶ C}
      {qA : A ⟶ ambientOppositeCatInfinity.{u + 1}}
      {qB : B ⟶ ambientOppositeCatInfinity.{u + 1}}
      {qC : C ⟶ ambientOppositeCatInfinity.{u + 1}}
      (h1 : f ≫ qB = qA) (h2 : g ≫ qC = qB),
      simplicialOvercategoryRestrict g h2 ≫ simplicialOvercategoryRestrict f h1 =
        simplicialOvercategoryRestrict (f ≫ g) (by rw [Category.assoc, h2, h1]) := by
    intro A B C f g qA qB qC h1 h2
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialOvercategoryHomEquiv qA (stdSimplex.obj d.unop)).injective
    apply Subtype.ext
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      ← Category.assoc, simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_restrict,
      simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← simplicialJoinBifunctor.map_comp]
    congr 2
  have hSqU_restr : sqPosetInclU.{u + 2} ≫ partAQ hX U U' δ_U = q_U := by
    have h1 : sqPosetInclU.{u + 2} = lPosetInclU ≫ nerveMap lPosetToSq.monotone.functor := by
      dsimp only [sqPosetInclU, lPosetInclU]; rw [Category.assoc, nerveMap_comp_eq]; rfl
    rw [h1, Category.assoc]; exact partAQL_comp_lPosetInclU hX U U' δ_U
  have hSqD_restr : sqPosetInclD.{u + 2} ≫ partAQ hX U U' δ_U = q_D := by
    have h1 : sqPosetInclD.{u + 2} = lPosetInclD ≫ nerveMap lPosetToSq.monotone.functor := by
      dsimp only [sqPosetInclD, lPosetInclD]; rw [Category.assoc, nerveMap_comp_eq]; rfl
    rw [h1, Category.assoc]; exact partAQL_comp_lPosetInclD hX U U' δ_U
  have hxU_eq : x_U = (simplicialOvercategoryRestrict sqPosetInclU hSqU_restr).app (op ⦋0⦌) x_Q := by
    have h1 : lPosetInclU.{u + 2} ≫ nerveMap lPosetToSq.monotone.functor = sqPosetInclU.{u + 2} := by
      dsimp only [sqPosetInclU, lPosetInclU]; rw [Category.assoc, nerveMap_comp_eq]; rfl
    dsimp only [x_U]; rw [hσU_xU, hf₀_xQ]
    change (simplicialOvercategoryRestrict (nerveMap lPosetToSq.{u + 2}.monotone.functor) rfl ≫
      simplicialOvercategoryRestrict lPosetInclU (partAQL_comp_lPosetInclU hX U U' δ_U)).app (op ⦋0⦌) x_Q = _
    rw [hResComp]
    have key : ∀ {f₁ f₂ : (Δ[1] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2}} (hf : f₁ = f₂)
        (h₁ : f₁ ≫ partAQ hX U U' δ_U = q_U) (h₂ : f₂ ≫ partAQ hX U U' δ_U = q_U),
        simplicialOvercategoryRestrict f₁ h₁ = simplicialOvercategoryRestrict f₂ h₂ := by
      rintro _ _ rfl _ _; rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (key h1 _ _) (op ⦋0⦌)) x_Q
  let x_D : (simplicialOvercategory q_D) _⦋0⦌ :=
    (pullback.fst (simplicialOvercategoryProjection q_D) pAmb).app (op ⦋0⦌) x_D0
  have hxD_eq : x_D = (simplicialOvercategoryRestrict sqPosetInclD hSqD_restr).app (op ⦋0⦌) x_Q := by
    have h1 : lPosetInclD.{u + 2} ≫ nerveMap lPosetToSq.monotone.functor = sqPosetInclD.{u + 2} := by
      dsimp only [sqPosetInclD, lPosetInclD]; rw [Category.assoc, nerveMap_comp_eq]; rfl
    dsimp only [x_D]; rw [hxD0_fst, hf₀_xQ]
    change (simplicialOvercategoryRestrict (nerveMap lPosetToSq.{u + 2}.monotone.functor) rfl ≫
      simplicialOvercategoryRestrict lPosetInclD (partAQL_comp_lPosetInclD hX U U' δ_U)).app (op ⦋0⦌) x_Q = _
    rw [hResComp]
    have key : ∀ {f₁ f₂ : (Δ[1] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2}} (hf : f₁ = f₂)
        (h₁ : f₁ ≫ partAQ hX U U' δ_U = q_D) (h₂ : f₂ ≫ partAQ hX U U' δ_U = q_D),
        simplicialOvercategoryRestrict f₁ h₁ = simplicialOvercategoryRestrict f₂ h₂ := by
      rintro _ _ rfl _ _; rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (key h1 _ _) (op ⦋0⦌)) x_Q
  -- Apply `sqPoset_hd0_comp_hw0_eq_ha2`!
  obtain ⟨θ_P, h_w0, h0_U_raw, h2_U_raw, h0_D_raw, h2_D_raw, u_C, e_D, e_U, he_D_raw, he_U_raw, hSqPoset⟩ :=
    sqPoset_hd0_comp_hw0_eq_ha2 (X_qc := partAX_qc hX) (C_U := partAC hX U)
      (partAp hX U) U' δ_U x_Q hxQ_proj hxQ_bot hxQ_topRight w₀ hw₀_xQ
  -- Apply `H_D_vertex_edge_eq_hd0` at `x_D`!
  have hxD_proj : (simplicialOvercategoryProjection q_D).app (op ⦋0⦌) x_D =
      coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U) := by
    have hCond := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := simplicialOvercategoryProjection q_D) (g := pAmb)) (op ⦋0⦌)) x_D0
    exact hCond.trans ((congrArg (pAmb.app (op ⦋0⦌)) hxD0_snd).trans (pAmb_app_ulift hX U))
  obtain ⟨h0_HD, h2_HD, h0_D2, h2_D2, a_HD, b_HD, e_HD, e_D2, he_HD_edge, he_D2_edge, hHD_eq_D2⟩ :=
    H_D_vertex_edge_eq_hd0 H_D hHD_proj hHD_0 hHD_1 C_U x_D hxD_proj
  -- Build `sq_K : Δ[1] ⊗ Δ[1] ⟶ Z_U` from `e_K`!
  let sq_K : (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ Z_U :=
    ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[1] : SSet.{u + 2})) ≫
      MonoidalClosed.uncurry (e_K ≫
        (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b_U).hom ≫
        (equivalenceCore _).ι)
  let left_K := Edge.mk' (SSet.yonedaEquiv
    (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq_K))
  let bot_K := Edge.mk' (SSet.yonedaEquiv
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K))
  let top_K := Edge.mk' (SSet.yonedaEquiv
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K))
  let right_K := Edge.mk' (SSet.yonedaEquiv
    (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq_K))
  obtain ⟨hLB, hTR, hLT, hBR, hSqK⟩ := homotopySquare_comm sq_K
  -- Step 1: Identify `left_K` (by definition of `sq_K`).
  have hLeft_evG : SSet.yonedaEquiv.symm left_K.edge =
      lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq_K :=
    Equiv.symm_apply_apply SSet.yonedaEquiv _
  -- Step 2: Identify `right_K` with `d_U` applied to `f_w0`.
  let f_w0 : qcArrow.{u}.1 ⟶ C_U.1 := fiberVertexFunctor qcArrow.{u} C_U w₀
  have hRight_eq : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq_K =
      (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.map f_w0 ≫ d_U := by
    have hδ0_eK : stdSimplex.δ (0 : Fin 2) ≫ e_K =
        pullback.lift (SSet.yonedaEquiv.symm (r_D1_S.app (op ⦋0⦌) x_D0) ≫ m₁_amb) (𝟙 _)
          (by
            have hw : m₁_amb ≫ Q_1.hom = pullback.snd _ pAmb :=
              Over.w ((classifierOverAmbIso p qcArrow.{u}).hom ≫ classifierCoefficientMap p Z hZ hpZ qcArrow.{u})
            rw [Category.assoc, hw, Category.id_comp, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
            have hSnd : (pullback.snd _ pAmb).app (op ⦋0⦌) (r_D1_S.app (op ⦋0⦌) x_D0) = ULift.up U := by
              change (r_D1_S ≫ pullback.snd _ pAmb).app (op ⦋0⦌) x_D0 = ULift.up U
              dsimp only [r_D1_S]; rw [pullback.lift_snd]; exact hxD0_snd
            rw [hSnd]) := by
      apply pullback.hom_ext
      · rw [Category.assoc, he_K_fst, pullback.lift_fst]
        have hS1 : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const x_D0) (SSet.yonedaEquiv.symm coherentIso.hom.edge) =
            SSet.const x_D0 ≫ coherentEndpoint P_D coherentIso.x₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [coherentEndpoint, SSet.comp_const]
          · rw [Category.assoc, lift_snd, Category.assoc, coherentEndpoint, lift_snd, SSet.comp_const]
            apply SSet.yonedaEquiv.injective
            rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
            exact coherentIso.hom.tgt_eq
        rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)), hS1, Category.assoc, hK_1, ← Category.assoc,
          SSet.const_comp, SSet.yonedaEquiv_symm_zero]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hNat1 : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[1] : SSet.{u + 2})) =
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[0] : SSet.{u + 2})) ≫
          ((catInfinity.lift qcArrow.{u}) ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    dsimp only [sq_K]
    rw [← Category.assoc, hNat1, Category.assoc, Category.assoc, ← uncurry_natural_left,
      ← Category.assoc (stdSimplex.δ (0 : Fin 2)), hδ0_eK]
    -- Cast `w₀` across `hLab_U` to apply `classifierCoefficientMap_fiber_vertex_eq`!
    have hVertCast : ∀ {A : SmallQuasicategory.{u + 1}ᵒᵖ} (hA : A = op C_U)
        (w : (HigherToposTheory.rightMappingSpace (coherentNerveVertex A)
          (coherentNerveVertex (coefficientObject qcArrow.{u}))) _⦋0⦌),
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (coefficientObject qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex A))).app (op ⦋0⦌) w =
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (coefficientObject qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (op C_U)))).app (op ⦋0⦌) w₀ →
        L.map (fiberVertexFunctor qcArrow.{u} A.unop w) =
          L.map f_w0 ≫ eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop) hA.symm) := by
      rintro _ rfl w hw
      simp only [eqToHom_refl, Category.comp_id]
      have hwEq : w = w₀ := by
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hw]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      subst hwEq; rfl
    let w₀_ev : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (evaluatedLabel p (ULift.up U)))
        (coherentNerveVertex (coefficientObject qcArrow.{u}))) _⦋0⦌ :=
      (eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦
        HigherToposTheory.rightMappingSpace (coherentNerveVertex a)
          (coherentNerveVertex (coefficientObject qcArrow.{u}))) hLab_U.symm)).app
        (op ⦋0⦌) w₀
    have hw₀_ev_fst : (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (coefficientObject qcArrow.{u})) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (evaluatedLabel p (ULift.up U))))).app (op ⦋0⦌) w₀_ev =
      (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (coefficientObject qcArrow.{u})) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (op C_U)))).app (op ⦋0⦌) w₀ := by
      have key : ∀ {A : SmallQuasicategory.{u + 1}ᵒᵖ} (hA : A = op C_U),
          (pullback.fst (simplicialOvercategoryProjection
            (SSet.const (coherentNerveVertex (coefficientObject qcArrow.{u})) :
              (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
            (SSet.const (coherentNerveVertex A))).app (op ⦋0⦌)
            ((eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦
              HigherToposTheory.rightMappingSpace (coherentNerveVertex a)
                (coherentNerveVertex (coefficientObject qcArrow.{u}))) hA.symm)).app (op ⦋0⦌) w₀) =
          (pullback.fst (simplicialOvercategoryProjection
            (SSet.const (coherentNerveVertex (coefficientObject qcArrow.{u})) :
              (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
            (SSet.const (coherentNerveVertex (op C_U)))).app (op ⦋0⦌) w₀ := by
        rintro _ rfl; simp
      exact key hLab_U
    have hClassifier := classifierCoefficientMap_fiber_vertex_eq p Z hZ hpZ qcArrow.{u} (ULift.up U) w₀_ev
    have hQyEq : (pullback.lift (SSet.yonedaEquiv.symm (r_D1_S.app (op ⦋0⦌) x_D0) ≫ m₁_amb) (𝟙 _)
          (by
            have hw : m₁_amb ≫ Q_1.hom = pullback.snd _ pAmb :=
              Over.w ((classifierOverAmbIso p qcArrow.{u}).hom ≫ classifierCoefficientMap p Z hZ hpZ qcArrow.{u})
            rw [Category.assoc, hw, Category.id_comp, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
            have hSnd : (pullback.snd _ pAmb).app (op ⦋0⦌) (r_D1_S.app (op ⦋0⦌) x_D0) = ULift.up U := by
              change (r_D1_S ≫ pullback.snd _ pAmb).app (op ⦋0⦌) x_D0 = ULift.up U
              dsimp only [r_D1_S]; rw [pullback.lift_snd]; exact hxD0_snd
            rw [hSnd]) : (Δ[0] : SSet.{u + 2}) ⟶ pullback Q_1.hom b_U) =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift
            (SSet.yonedaEquiv.symm w₀_ev ≫ pullback.fst _ _) (SSet.const (ULift.up U))
            (by
              rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const, SSet.const_comp,
                pAmb_app_ulift hX U, hLab_U]))) ≫ m₁_amb) (𝟙 _)
          (by
            have hw : m₁_amb ≫ Q_1.hom = pullback.snd _ pAmb :=
              Over.w ((classifierOverAmbIso p qcArrow.{u}).hom ≫ classifierCoefficientMap p Z hZ hpZ qcArrow.{u})
            rw [Category.assoc, hw, Category.id_comp, Equiv.symm_apply_apply, pullback.lift_snd]))) := by
      rw [Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, Equiv.symm_apply_apply]
        congr 1; rw [hxD0_rD1, Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hw₀_ev_fst]
        · rw [pullback.lift_snd, pullback.lift_snd]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hQyEq]
    refine (congrArg (fun m ↦ lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[0] : SSet.{u + 2})) ≫ m) hClassifier).trans ?_
    have hFst : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[0] : SSet.{u + 2})) ≫
        fst (catInfinity.lift qcArrow.{u}) (Δ[0] : SSet.{u + 2}) =
        (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv := by
      rw [whiskerRight_fst, lift_fst_assoc, Category.id_comp]
    rw [reassoc_of% hFst, hVertCast hLab_U w₀_ev hw₀_ev_fst, Category.assoc, ← hd_U]
  -- Step 3: Identify `bot_K` with `d_U` applied to `e_D`!
  let u_HS : (Δ[1] : SSet.{u + 2}) ⟶ P_0_amb :=
    lift (SSet.const x_D0) (SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ H_S
  have huHS_snd : u_HS ≫ pullback.snd _ pAmb = SSet.const (ULift.up U) := by
    dsimp only [u_HS, H_S]
    rw [Category.assoc, pullback.lift_snd, ← Category.assoc, lift_fst, SSet.const_comp, hxD0_snd]
  have hBot_fst : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      sq_K ≫ (pullback.fst Z.hom (MarkedSSet.sharp.map b_U)).hom =
      u_HS ≫ (coefficientPointEval p Z hZ hpZ).hom := by
    let pt0 : (catInfinity.lift qcPoint.{u}) _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 0)
    have hL : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
        ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[1] : SSet.{u + 2})) =
        lift (SSet.const pt0) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
          (L.map δ₀ ▷ (Δ[1] : SSet.{u + 2})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ULift.ext; apply stdSimplex.ext; intro j; rfl
      · dsimp only [L]; simp only [Category.assoc, whiskerRight_snd, lift_snd]
    dsimp only [sq_K]
    rw [← Category.assoc, ← Category.assoc, hL, Category.assoc, Category.assoc,
      ← Category.assoc (L.map δ₀ ▷ (Δ[1] : SSet.{u + 2}))]
    erw [← coefficientRestrictionMap_fiber_uncurry_gen (L.map δ₀) Z hZ b_U e_K]
    let e_K0 := e_K ≫ vertexFiberMap Q_1.hom Q_0.hom d₀.left (Over.w d₀) b_U
    have hFam0 := MarkedSSet.coefficientVertexCoreIso_family (catInfinity.lift qcPoint.{u}) Z hZ b_U e_K0
    rw [Category.assoc]
    erw [hFam0]
    have hAdjEq : (((Over.mapPullbackAdj b_U).homEquiv (MarkedSSet.coefficientPointProbe (Δ[1] : SSet.{u + 2})) Q_0).symm
          (MarkedSSet.coefficientPointProbeHomEquiv (Δ[1] : SSet.{u + 2}) _ e_K0)) =
        (Over.homMk u_HS (by
          change u_HS ≫ pullback.snd _ pAmb = stdSimplex.isTerminalObj₀.from _ ≫ b_U
          rw [huHS_snd, SSet.comp_const]) : Over.mk (stdSimplex.isTerminalObj₀.from _ ≫ b_U) ⟶
          (Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))))) ≫
        ((classifierOverAmbIso p qcPoint.{u}).hom ≫ classifierCoefficientMap p Z hZ hpZ qcPoint.{u}) := by
      rw [(Over.mapPullbackAdj b_U).homEquiv_counit]
      apply Over.OverMorphism.ext
      change e_K0 ≫ pullback.fst Q_0.hom b_U = u_HS ≫ m₀_amb
      dsimp only [e_K0, vertexFiberMap, u_HS]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, he_K_fst, Category.assoc, hK_d0, Category.assoc]
    change lift (SSet.const pt0) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      (β_ (catInfinity.lift qcPoint.{u}) (Δ[1] : SSet.{u + 2})).hom ≫
      ((MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) _ Z).symm
        (((Over.mapPullbackAdj b_U).homEquiv (MarkedSSet.coefficientPointProbe (Δ[1] : SSet.{u + 2})) Q_0).symm
          (MarkedSSet.coefficientPointProbeHomEquiv (Δ[1] : SSet.{u + 2}) _ e_K0))).left.hom = _
    rw [hAdjEq, coefficientOverHomEquiv_symm_precomp]
    dsimp only [coefficientPointEval]
    change lift (SSet.const pt0) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      (β_ (catInfinity.lift qcPoint.{u}) (Δ[1] : SSet.{u + 2})).hom ≫
      (u_HS ⊗ₘ 𝟙 (catInfinity.lift qcPoint.{u})) ≫ _ =
      u_HS ≫ lift (𝟙 P_0_amb) (SSet.const pt0) ≫ _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
  obtain ⟨h0_uHS, h2_uHS, huHS_eval⟩ :=
    fiber_coefficientPointEval_oneSimplex p Z hZ hpZ (ULift.up U) C_U hLab_U u_HS huHS_snd
  have hBot_edge : bot_K.edge = (evalPointHom C_U ≫ d_U).app (op ⦋1⦌) (twoSimplexHomEdge1 _ h0_HD h2_HD) := by
    have hMapEq : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq_K =
        SSet.yonedaEquiv.symm ((evalPointHom C_U ≫ d_U).app (op ⦋1⦌) (twoSimplexHomEdge1 _ h0_uHS h2_uHS)) := by
      apply (cancel_mono (pullback.fst Z.hom (MarkedSSet.sharp.map b_U)).hom).1
      rw [Category.assoc, hBot_fst, huHS_eval, ← SSet.yonedaEquiv_symm_comp,
        ← SSet.yonedaEquiv_symm_comp, hd_U]
      simp only [Category.assoc]; rfl
    have hTauEq : (u_HS ≫ pullback.fst _ pAmb) =
        lift (SSet.const x_D) (SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ H_D := by
      dsimp only [u_HS, H_S, x_D]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp, lift_fst]
      · simp
    have hEdgeCast : ∀ {f₁ f₂ : (Δ[1] : SSet.{u + 2}) ⟶
          simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))}
        (hf : f₁ = f₂)
        (h0₁ : (SSet.yonedaEquiv (opTwoSimplex ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv _ (Δ[1] : SSet.{u + 2}) f₁).val))).obj (thickObj 2 0) = qcPoint.{u})
        (h2₁ : (SSet.yonedaEquiv (opTwoSimplex ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv _ (Δ[1] : SSet.{u + 2}) f₁).val))).obj (thickObj 2 2) = C_U)
        (h0₂ : (SSet.yonedaEquiv (opTwoSimplex ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv _ (Δ[1] : SSet.{u + 2}) f₂).val))).obj (thickObj 2 0) = qcPoint.{u})
        (h2₂ : (SSet.yonedaEquiv (opTwoSimplex ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv _ (Δ[1] : SSet.{u + 2}) f₂).val))).obj (thickObj 2 2) = C_U),
        twoSimplexHomEdge1 _ h0₁ h2₁ = twoSimplexHomEdge1 _ h0₂ h2₂ := by
      rintro _ _ rfl _ _ _ _; rfl
    dsimp only [bot_K]
    rw [Edge.mk'_edge, hMapEq, Equiv.apply_symm_apply]
    exact congrArg ((evalPointHom C_U ≫ d_U).app (op ⦋1⦌)) (hEdgeCast hTauEq h0_uHS h2_uHS h0_HD h2_HD)
  -- Step 4: Prove `IsIso (homMk top_K)` because both endpoints of `top_K` are final in `Z_U`!
  have hTop_src_final : IsFinal Z_U (Z_U.δ (1 : Fin 2) top_K.edge) := by
    have hSrcEq : Z_U.δ (1 : Fin 2) top_K.edge = vertexOfQ0Fiber Z hZ (ULift.up U) q₀_xD0 := by
      dsimp only [top_K, sq_K]
      rw [Edge.mk'_edge, ← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc]
      let pt0 : (L.obj qcPoint.{u}.1) _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 0)
      have hPtMap : stdSimplex.δ (1 : Fin 2) ≫
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
          ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[1] : SSet.{u + 2})) =
          lift (SSet.const pt0) (𝟙 (Δ[0] : SSet.{u + 2})) ≫
            (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1) ▷ (Δ[0] : SSet.{u + 2})) ≫
            ((catInfinity.lift qcArrow.{u}) ◁ stdSimplex.δ (1 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerLeft_fst, whiskerRight_fst, lift_fst_assoc, SSet.comp_const,
            SSet.const_comp]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
          apply ULift.ext; apply stdSimplex.ext; intro j; rfl
        · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [Category.assoc (stdSimplex.δ (1 : Fin 2)), hPtMap, Category.assoc, Category.assoc,
        ← uncurry_natural_left, ← Category.assoc (stdSimplex.δ (1 : Fin 2))]
      have hRestr := (coefficientRestrictionMap_fiber_uncurry_gen
        (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z hZ b_U
        (stdSimplex.δ (1 : Fin 2) ≫ e_K)).symm
      refine (congrArg (fun m ↦ SSet.yonedaEquiv (lift (SSet.const pt0) (𝟙 (Δ[0] : SSet.{u + 2})) ≫ m)) hRestr).trans ?_
      rw [hq₀_eq, SSet.yonedaEquiv_comp]
      have hPair : SSet.yonedaEquiv (lift (SSet.const pt0) (𝟙 (Δ[0] : SSet.{u + 2}))) =
          (pt0, stdSimplex.obj₀Equiv.symm 0) :=
        Prod.ext
          (by
            change (fst (catInfinity.lift qcPoint.{u}) (Δ[0] : SSet.{u + 2})).app (op ⦋0⦌)
              (SSet.yonedaEquiv (lift (SSet.const pt0) (𝟙 (Δ[0] : SSet.{u + 2})))) = pt0
            rw [← SSet.yonedaEquiv_comp, lift_fst, SSet.yonedaEquiv_const])
          (by
            change (snd (catInfinity.lift qcPoint.{u}) (Δ[0] : SSet.{u + 2})).app (op ⦋0⦌)
              (SSet.yonedaEquiv (lift (SSet.const pt0) (𝟙 (Δ[0] : SSet.{u + 2})))) = stdSimplex.obj₀Equiv.symm 0
            rw [← SSet.yonedaEquiv_comp, lift_snd]
            apply stdSimplex.ext; intro j; fin_cases j; rfl)
      rw [hPair]; rfl
    rw [hSrcEq]; exact hFin_q0
  have hTop_tgt_final : IsFinal Z_U (Z_U.δ (0 : Fin 2) top_K.edge) := by
    have hTgtEq : Z_U.δ (0 : Fin 2) top_K.edge =
        d_U.app (op ⦋0⦌) ((L.map f_w0).app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0))) := by
      rw [hTR]
      dsimp only [right_K]
      rw [Edge.mk'_edge, hRight_eq, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      congr 2
      apply ULift.ext; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [hTgtEq]
    have hoU_lift : IsFinal (catInfinity.lift C_U) (ULift.up o_U) :=
      (isFinal_ulift_iff (X := C_U.1) (x := o_U)).2 ho_U
    have hSrc_δU : (L.map (SSet.yonedaEquiv.symm δ_U.edge)).app (op ⦋0⦌)
        (ULift.up (stdSimplex.obj₀Equiv.symm 0)) = ULift.up o_U := by
      apply ULift.ext
      have h1 := (edge_map_src_tgt (𝟙 C_U.1) δ_U).1
      simp only [Category.comp_id, NatTrans.id_app, types_id_apply] at h1
      exact h1
    have hIso0 : HomotopyCategory.mk ((L.map f_w0).app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0))) ≅
        HomotopyCategory.mk (ULift.up o_U) :=
      (h_w0.app (HomotopyCategory.mk (ULift.up (stdSimplex.obj₀Equiv.symm 0)))).trans
        (eqToIso (congrArg HomotopyCategory.mk hSrc_δU))
    have hFw0_final : IsFinal (catInfinity.lift C_U)
        ((L.map f_w0).app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0))) :=
      isFinal_of_homotopyIso hIso0 hoU_lift
    have hdU_cat : categoricalEquivalences d_U := by
      rw [hd_U]
      exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences_dFib p Z hZ hpZ (ULift.up U))
    exact (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hdU_cat _).1 hFw0_final
  have hTop_iso : IsIso (homMk top_K) := isIso_homMk_of_isFinal hTop_src_final hTop_tgt_final top_K
  -- Step 5: Assemble the final identity in `Ho(Z_U)` from `hSqK` + `hSqPoset` + naturality of `h_w0`!
  -- First align `e_D` and `e_HD` (they share the same edge as `e_D2`!).
  have hEdgeD_eq : e_D.edge = e_D2.edge := by
    rw [he_D_raw, he_D2_edge]
    have hTauD_eq : opTwoSimplex ((simplicialJoinStdIso.{u + 2} 0 1).inv ≫
        (simplicialOvercategoryHomEquiv q_D (Δ[0] : SSet.{u + 2}) (SSet.const x_D)).val) =
        opTwoSimplex ((simplicialJoinStdIso.{u + 2} 0 1).inv ≫
          (simplicialOvercategoryHomEquiv q_D (Δ[0] : SSet.{u + 2})
            (SSet.const ((simplicialOvercategoryRestrict sqPosetInclD hSqD_restr).app (op ⦋0⦌) x_Q))).val) := by
      rw [hxD_eq]
    have hCastD : ∀ {σ₁ σ₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hσ : σ₁ = σ₂)
        (ha1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 0) = qcPoint.{u})
        (hb1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 2) = C_U)
        (ha2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 0) = qcPoint.{u})
        (hb2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 2) = C_U),
        twoSimplexHomEdge1 σ₁ ha1 hb1 = twoSimplexHomEdge1 σ₂ ha2 hb2 := by
      rintro _ _ rfl _ _ _ _; rfl
    exact congrArg ((evalPointHom C_U).app (op ⦋1⦌)) (hCastD hTauD_eq.symm h0_D_raw h2_D_raw h0_D2 h2_D2)
  have hu_eq : u_C = a_HD := by rw [← e_D.src_eq, hEdgeD_eq, e_D2.src_eq]
  have hb_eq : (L.map f_w0).app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 1)) = b_HD := by
    rw [← e_D.tgt_eq, hEdgeD_eq, e_D2.tgt_eq]
  have hBot_src_eq : Z_U.δ (1 : Fin 2) bot_K.edge = d_U.app (op ⦋0⦌) u_C := by
    rw [hBot_edge, NatTrans.comp_app, types_comp_apply, ← he_HD_edge, hu_eq]; exact (e_HD.map d_U).src_eq
  have hBot_tgt_eq : Z_U.δ (0 : Fin 2) bot_K.edge =
      d_U.app (op ⦋0⦌) ((L.map f_w0).app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 1))) := by
    rw [hBot_edge, NatTrans.comp_app, types_comp_apply, ← he_HD_edge, hb_eq]; exact (e_HD.map d_U).tgt_eq
  have hBot_hom : homMk bot_K =
      eqToHom (congrArg HomotopyCategory.mk hBot_src_eq) ≫
      (mapHomotopyCategory d_U).map (homMk e_D) ≫
      eqToHom (congrArg HomotopyCategory.mk hBot_tgt_eq.symm) := by
    have hED_eq_eHD : eqToHom (congrArg HomotopyCategory.mk hu_eq) ≫ homMk e_HD ≫
        eqToHom (congrArg HomotopyCategory.mk hb_eq.symm) = homMk e_D := by
      rw [hHD_eq_D2]
      have key : ∀ {x₁ y₁ x₂ y₂ : (catInfinity.lift C_U) _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
          (f₁ : Edge x₁ y₁) (f₂ : Edge x₂ y₂), f₁.edge = f₂.edge →
          eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk f₁ ≫
            eqToHom (congrArg HomotopyCategory.mk hy) = homMk f₂ := by
        rintro _ _ _ _ rfl rfl f₁ f₂ h; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg homMk (Edge.ext h)
      exact key hu_eq.symm hb_eq.symm e_D2 e_D hEdgeD_eq.symm
    rw [← hED_eq_eHD, Functor.map_comp, Functor.map_comp]
    have hSrcA : Z_U.δ (1 : Fin 2) bot_K.edge = d_U.app (op ⦋0⦌) a_HD :=
      hBot_src_eq.trans (congrArg (d_U.app (op ⦋0⦌)) hu_eq)
    have hTgtB : Z_U.δ (0 : Fin 2) bot_K.edge = d_U.app (op ⦋0⦌) b_HD :=
      hBot_tgt_eq.trans (congrArg (d_U.app (op ⦋0⦌)) hb_eq)
    have hMapEdge : homMk bot_K =
        eqToHom (congrArg HomotopyCategory.mk hSrcA) ≫
        (mapHomotopyCategory d_U).map (homMk e_HD) ≫
        eqToHom (congrArg HomotopyCategory.mk hTgtB.symm) := by
      change homMk bot_K = _ ≫ homMk (e_HD.map d_U) ≫ _
      have key : ∀ {x₁ y₁ x₂ y₂ : Z_U _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
          (f₁ : Edge x₁ y₁) (f₂ : Edge x₂ y₂), f₁.edge = f₂.edge →
          f₂ = f₂ ∧ homMk f₁ = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk f₂ ≫
            eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
        rintro _ _ _ _ rfl rfl f₁ f₂ h
        refine ⟨rfl, ?_⟩
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg homMk (Edge.ext h)
      exact (key hSrcA hTgtB bot_K (e_HD.map d_U)
        (hBot_edge.trans (by rw [NatTrans.comp_app, types_comp_apply, ← he_HD_edge]; rfl))).2
    rw [hMapEdge]
    simp only [CategoryTheory.eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  -- Assemble final square via `step3dA_final_eq`!
  let a_g0 : Z_U _⦋0⦌ := Z_U.δ (1 : Fin 2) left_K.edge
  let e_evG : Edge a_g0 (d_U.app (op ⦋0⦌) u_C) := ⟨left_K.edge, rfl, hLB.trans hBot_src_eq⟩
  obtain ⟨iso_k0, hFinal⟩ := step3dA_final_eq C_U Z_U d_U (partAp hX U) U' δ_U f_w0 θ_P h_w0
    u_C e_D e_U sq_K hLB hTR hLT hBR hSqK hTop_iso hBot_src_eq hBot_tgt_eq hBot_hom hRight_eq hSqPoset
  -- Cast `h0_U`, `h2_U`, `e_U` from `x_Q`'s `x_U` to `σ_U`'s `x_U` via `hxU_eq`!
  have hTauU_eq : τ_U = opTwoSimplex ((simplicialJoinStdIso.{u + 2} 0 1).inv ≫
      (simplicialOvercategoryHomEquiv q_U (Δ[0] : SSet.{u + 2}) (SSet.const
        ((simplicialOvercategoryRestrict sqPosetInclU hSqU_restr).app (op ⦋0⦌) x_Q))).val) := by
    dsimp only [τ_U]; rw [hxU_eq]
  have h0_U : (SSet.yonedaEquiv τ_U).obj (thickObj 2 0) = qcPoint.{u} := by rw [hTauU_eq]; exact h0_U_raw
  have h2_U : (SSet.yonedaEquiv τ_U).obj (thickObj 2 2) = partAC hX U := by rw [hTauU_eq]; exact h2_U_raw
  have he_U_eq : e_U.edge = (evalPointHom (partAC hX U)).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_U h0_U h2_U) := by
    rw [he_U_raw]
    have key : ∀ {σ₁ σ₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hσ : σ₁ = σ₂)
        (ha1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 0) = qcPoint.{u})
        (hb1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 2) = partAC hX U)
        (ha2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 0) = qcPoint.{u})
        (hb2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 2) = partAC hX U),
        twoSimplexHomEdge1 σ₁ ha1 hb1 = twoSimplexHomEdge1 σ₂ ha2 hb2 := by
      rintro _ _ rfl _ _ _ _; rfl
    exact congrArg ((evalPointHom (partAC hX U)).app (op ⦋1⦌)) (key hTauU_eq.symm h0_U_raw h2_U_raw h0_U h2_U)
  have hLeft_evG' : SSet.yonedaEquiv.symm e_evG.edge =
      lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[1] : SSet.{u + 2})) ≫
      MonoidalClosed.uncurry (e_K ≫
        (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b_U).hom ≫
        (equivalenceCore _).ι) := hLeft_evG
  exact ⟨θ_P, h0_U, h2_U, u_C, e_U, a_g0, e_evG, iso_k0, he_U_eq, hLeft_evG', hFinal⟩

/-- Helper: equivalence on homotopy categories induced by a categorical equivalence of quasicategories. -/
private def homotopyCategoryEquivalenceOfCatEq {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) (hf : categoricalEquivalences f) :
    A.HomotopyCategory ≌ B.HomotopyCategory :=
  haveI : (mapHomotopyCategory f).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
  (mapHomotopyCategory f).asEquivalence

/-- Helper: functoriality natural isomorphism `mapHomotopyCategory (f ≫ g) ≅ mapHomotopyCategory f ⋙ mapHomotopyCategory g`. -/
private def mapHomotopyCategoryCompIso {A B C : SSet.{v}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory (f ≫ g) ≅ mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g))

/-- Helper: 2-out-of-3 on a 2-simplex `σ : Δ[2] ⟶ C`: if `δ 2 σ` and `δ 1 σ` are isomorphisms
in `Ho(C)`, then `δ 0 σ` is an isomorphism in `Ho(C)`. -/
private theorem isIso_δ0_of_twoSimplex {C : SSet.{v}} [C.Quasicategory]
    (σ : (Δ[2] : SSet.{v}) ⟶ C)
    (h2 : IsIso (homMk (Edge.mk' (C.δ (2 : Fin 3) (SSet.yonedaEquiv σ)))))
    (h1 : IsIso (homMk (Edge.mk' (C.δ (1 : Fin 3) (SSet.yonedaEquiv σ))))) :
    IsIso (homMk (Edge.mk' (C.δ (0 : Fin 3) (SSet.yonedaEquiv σ)))) := by
  let s := SSet.yonedaEquiv σ
  let e2 := Edge.mk' (C.δ (2 : Fin 3) s)
  let e0 := Edge.mk' (C.δ (0 : Fin 3) s)
  let e1 := Edge.mk' (C.δ (1 : Fin 3) s)
  have h20 : C.δ (0 : Fin 2) e2.edge = C.δ (1 : Fin 2) e0.edge :=
    congrArg (fun f ↦ f s) (C.δ_comp_δ (i := 0) (j := 1) (Fin.zero_le _))
  have h21 : C.δ (1 : Fin 2) e2.edge = C.δ (1 : Fin 2) e1.edge :=
    congrArg (fun f ↦ f s) (C.δ_comp_δ (i := 1) (j := 1) le_rfl)
  have h01 : C.δ (0 : Fin 2) e0.edge = C.δ (0 : Fin 2) e1.edge :=
    congrArg (fun f ↦ f s) (C.δ_comp_δ (i := 0) (j := 0) le_rfl).symm
  let f2 : Edge (C.δ (1 : Fin 2) e1.edge) (C.δ (0 : Fin 2) e2.edge) := ⟨e2.edge, h21, rfl⟩
  let f0 : Edge (C.δ (0 : Fin 2) e2.edge) (C.δ (0 : Fin 2) e1.edge) := ⟨e0.edge, h20.symm, h01⟩
  have hComp : homMk f2 ≫ homMk f0 = homMk e1 :=
    SSet.HomotopyCategory.homMk_comp_homMk ⟨s, rfl, rfl, rfl⟩
  have hf2_iso : IsIso (homMk f2) := isIso_homMk_of_edge_eq e2 f2 rfl h2
  have hf0_iso : IsIso (homMk f0) := by
    have : IsIso (homMk f2 ≫ homMk f0) := hComp.symm ▸ h1
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hf2_iso this
  exact isIso_homMk_of_edge_eq f0 e0 rfl hf0_iso


set_option maxHeartbeats 1200000 in
/-- Pure homotopy-category diagram chase for Step 3d-C: given opaque fiber quasicategories
`Z_U, Fib_U, Fib_t0`, equivalences `d₀_fib, d₁_fib`, adjunctions `adj₁, adj₂`, natural isos
`K_nat, θ_P, θ_σ, θ_F`, and the 3-square identities `hStepA, hStepB, hUnit_eq`, concludes that
`(adj₂.homEquiv _ _).symm (homMk e_total)` is an isomorphism. -/
private theorem step3d_adjunction_iso_from_squares
    {X : SSet.{u + 1}} [X.Quasicategory] (U : X _⦋0⦌)
    (b_X_inv : X ⟶ X) (hb_X_inv : categoricalEquivalences b_X_inv)
    (C_U C₀ C₁ : SmallQuasicategory.{u + 1}) (hC₀ : C₀ = C_U)
    (p_U : X ⟶ C_U.1) (p_t0' : X ⟶ C₁.1) (hp_t0'_cat : categoricalEquivalences p_t0')
    (F : C₁.1 ⟶ C₀.1)
    (Z_U Fib_U Fib_t0 : SSet.{u + 2})
    [Z_U.Quasicategory] [Fib_U.Quasicategory] [Fib_t0.Quasicategory]
    (isoZ0 : Z_U ≅ Fib_U)
    (d_U : catInfinity.lift C_U ⟶ Z_U)
    (d₀_fib : catInfinity.lift C₀ ⟶ Fib_U) (d₀_cat : categoricalEquivalences d₀_fib)
    (d₁_fib : catInfinity.lift C₁ ⟶ Fib_t0) (d₁_cat : categoricalEquivalences d₁_fib)
    (hdU_eq_d0 : d_U ≫ isoZ0.hom = eqToHom (congrArg catInfinity.lift hC₀.symm) ≫ d₀_fib)
    (g_Z : Fib_t0 ⟶ Fib_U) (f_Z : Fib_U ⟶ Fib_t0)
    (adj₂ : mapHomotopyCategory f_Z ⊣ mapHomotopyCategory g_Z)
    (d_U_inv : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ C_U.1)
    (hd_U_inv : categoricalEquivalences d_U_inv)
    (π_U : GeometricMorphism.{u, u + 1} (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (adj₁ : mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) ⊣ mapHomotopyCategory π_U.inverseImage)
    (K_nat : mapHomotopyCategory (b_X_inv ≫ p_U) ≅
      mapHomotopyCategory (π_U.inverseImage ≫ d_U_inv))
    (δ_U : Edge (d_U_inv.app (op ⦋0⦌) (overcategoryVertex (Edge.id U)))
      (p_U.app (op ⦋0⦌) (b_X_inv.app (op ⦋0⦌) U)))
    (hUnit_eq : homMk δ_U ≫ K_nat.hom.app (HomotopyCategory.mk U) =
      (mapHomotopyCategory d_U_inv).map
        (adj₁.unit.app (HomotopyCategory.mk (overcategoryVertex (Edge.id U))) ≫
          eqToHom (congrArg (fun x ↦ (mapHomotopyCategory π_U.inverseImage).obj (HomotopyCategory.mk x))
            (simplicialOvercategoryProjection_overcategoryVertex (Edge.id U)))))
    (θ_P : mapHomotopyCategory (SSet.uliftFunctor.{u + 2, u + 1}.map p_U) ≅
      mapHomotopyCategory (SSet.uliftFunctor.{u + 2, u + 1}.map p_U))
    (θ_σ : mapHomotopyCategory (SSet.uliftFunctor.{u + 2, u + 1}.map (p_U ≫ eqToHom (congrArg Subtype.val hC₀.symm))) ≅
      mapHomotopyCategory (SSet.uliftFunctor.{u + 2, u + 1}.map p_t0' ≫ SSet.uliftFunctor.{u + 2, u + 1}.map F))
    (θ_F : mapHomotopyCategory (SSet.uliftFunctor.{u + 2, u + 1}.map F ≫ d₀_fib) ≅
      mapHomotopyCategory (d₁_fib ≫ g_Z))
    (u_CA : (catInfinity.lift C_U) _⦋0⦌) (u_B y₀_2s : (catInfinity.lift C₀) _⦋0⦌)
    (a_t0 y₁_2s : (catInfinity.lift C₁) _⦋0⦌) (a_g0_Z : Z_U _⦋0⦌)
    (e_UA : Edge u_CA ((SSet.uliftFunctor.{u + 2, u + 1}.map p_U).app (op ⦋0⦌) (ULift.up (b_X_inv.app (op ⦋0⦌) U))))
    (e_UB : Edge u_B ((SSet.uliftFunctor.{u + 2, u + 1}.map (p_U ≫ eqToHom (congrArg Subtype.val hC₀.symm))).app (op ⦋0⦌)
      (ULift.up (b_X_inv.app (op ⦋0⦌) U))))
    (e_γ_B : Edge u_B ((SSet.uliftFunctor.{u + 2, u + 1}.map F).app (op ⦋0⦌) a_t0))
    (e_γ_2s : Edge y₀_2s ((SSet.uliftFunctor.{u + 2, u + 1}.map F).app (op ⦋0⦌) y₁_2s))
    (e_t0 : Edge a_t0 ((SSet.uliftFunctor.{u + 2, u + 1}.map p_t0').app (op ⦋0⦌) (ULift.up (b_X_inv.app (op ⦋0⦌) U))))
    (he_t0_iso : IsIso (homMk e_t0))
    (e_evG_Z : Edge a_g0_Z (d_U.app (op ⦋0⦌) u_CA))
    (iso_k0_Z : HomotopyCategory.mk a_g0_Z ≅
      HomotopyCategory.mk (d_U.app (op ⦋0⦌) (ULift.up (d_U_inv.app (op ⦋0⦌) (overcategoryVertex (Edge.id U))))))
    (e_evG_0 : Edge (isoZ0.hom.app (op ⦋0⦌) a_g0_Z) (d₀_fib.app (op ⦋0⦌) y₀_2s))
    (e_total : Edge (isoZ0.hom.app (op ⦋0⦌) a_g0_Z) (g_Z.app (op ⦋0⦌) (d₁_fib.app (op ⦋0⦌) y₁_2s)))
    (he_U_same : (eqToHom (congrArg catInfinity.lift hC₀.symm)).app (op ⦋1⦌) e_UA.edge = e_UB.edge)
    (he_γ_same : e_γ_B.edge = e_γ_2s.edge)
    (hu_AB : (eqToHom (congrArg catInfinity.lift hC₀.symm)).app (op ⦋0⦌) u_CA = u_B)
    (hu_B2s : u_B = y₀_2s)
    (hat0_eq_y1 : a_t0 = y₁_2s)
    (hEvG_tgt : isoZ0.hom.app (op ⦋0⦌) (d_U.app (op ⦋0⦌) u_CA) = d₀_fib.app (op ⦋0⦌) y₀_2s)
    (he_evG_0_hom : homMk e_evG_0 =
      (mapHomotopyCategory isoZ0.hom).map (homMk e_evG_Z) ≫ eqToHom (congrArg HomotopyCategory.mk hEvG_tgt))
    (hStepA : homMk e_evG_Z ≫ (mapHomotopyCategory d_U).map
        (homMk e_UA ≫ θ_P.hom.app (HomotopyCategory.mk (ULift.up (b_X_inv.app (op ⦋0⦌) U)))) =
      iso_k0_Z.hom ≫ (mapHomotopyCategory d_U).map (homMk (edgeULiftUp δ_U)))
    (hStepB : homMk e_UB ≫ θ_σ.hom.app (HomotopyCategory.mk (ULift.up (b_X_inv.app (op ⦋0⦌) U))) =
      homMk e_γ_B ≫ (mapHomotopyCategory (SSet.uliftFunctor.{u + 2, u + 1}.map F)).map (homMk e_t0))
    (he_total : homMk e_total =
      homMk e_evG_0 ≫ (mapHomotopyCategory d₀_fib).map (homMk e_γ_2s) ≫ θ_F.hom.app (HomotopyCategory.mk y₁_2s)) :
    IsIso ((adj₂.homEquiv (HomotopyCategory.mk (isoZ0.hom.app (op ⦋0⦌) a_g0_Z))
      (HomotopyCategory.mk (d₁_fib.app (op ⦋0⦌) y₁_2s))).symm (homMk e_total)) := by
  subst hC₀
  simp only [eqToHom_refl, Category.id_comp, NatTrans.id_app,
    types_id_apply] at hdU_eq_d0 he_U_same hu_AB
  refine (fun {q : X ⟶ C₀.1} (hq : p_U = q)
      (θ_σ : mapHomotopyCategory (SSet.uliftFunctor.{u + 2, u + 1}.map q) ≅
        mapHomotopyCategory (SSet.uliftFunctor.{u + 2, u + 1}.map p_t0' ≫ SSet.uliftFunctor.{u + 2, u + 1}.map F))
      (e_UB : Edge u_B ((SSet.uliftFunctor.{u + 2, u + 1}.map q).app (op ⦋0⦌) (ULift.up (b_X_inv.app (op ⦋0⦌) U))))
      (he_U_same : e_UA.edge = e_UB.edge)
      (hStepB : homMk e_UB ≫ θ_σ.hom.app (HomotopyCategory.mk (ULift.up (b_X_inv.app (op ⦋0⦌) U))) =
        homMk e_γ_B ≫ (mapHomotopyCategory (SSet.uliftFunctor.{u + 2, u + 1}.map F)).map (homMk e_t0)) ↦ ?_)
    (Eq.symm (by simp only [eqToHom_refl, Category.comp_id])) θ_σ e_UB he_U_same hStepB
  subst hq
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let U' : X _⦋0⦌ := b_X_inv.app (op ⦋0⦌) U
  have := C₀.2; have := C₁.2
  have : (catInfinity.lift C₀).Quasicategory := (quasicategory_ulift_iff C₀.1).2 inferInstance
  have : (catInfinity.lift C₁).Quasicategory := (quasicategory_ulift_iff C₁.1).2 inferInstance
  have : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (L.obj (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : (L.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have hE_cat : categoricalEquivalences (L.map d_U_inv ≫ d₀_fib) :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hd_U_inv) d₀_cat
  have hF_cat : categoricalEquivalences (L.map (b_X_inv ≫ p_t0') ≫ d₁_fib) :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_uliftFunctor_map (categoricalEquivalences.comp_mem _ _ hb_X_inv hp_t0'_cat)) d₁_cat
  let E : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory ≌
      Fib_U.HomotopyCategory :=
    (homotopyCategoryULiftEquivalence.{u + 2} _).symm.trans
      (homotopyCategoryEquivalenceOfCatEq (L.map d_U_inv ≫ d₀_fib) hE_cat)
  let F_eqv : X.HomotopyCategory ≌ Fib_t0.HomotopyCategory :=
    (homotopyCategoryULiftEquivalence.{u + 2} X).symm.trans
      (homotopyCategoryEquivalenceOfCatEq (L.map (b_X_inv ≫ p_t0') ≫ d₁_fib) hF_cat)
  let iso1 : mapHomotopyCategory π_U.inverseImage ⋙ E.functor ≅
      mapHomotopyCategory (π_U.inverseImage ≫ d_U_inv) ⋙ homotopyCategoryULiftUp.{u + 2} C₀.1 ⋙
        mapHomotopyCategory d₀_fib :=
    (Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (homotopyCategoryULiftUpNatIso π_U.inverseImage) _ ≪≫
    Functor.associator _ _ _ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (homotopyCategoryULiftUp.{u + 2} X)
      ((mapHomotopyCategoryCompIso (L.map π_U.inverseImage) (L.map d_U_inv ≫ d₀_fib)).symm ≪≫
        eqToIso (by rw [← Category.assoc, ← L.map_comp]) ≪≫
        mapHomotopyCategoryCompIso (L.map (π_U.inverseImage ≫ d_U_inv)) d₀_fib) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (homotopyCategoryULiftUpNatIso (π_U.inverseImage ≫ d_U_inv)).symm _ ≪≫
    Functor.associator _ _ _
  let iso2 : mapHomotopyCategory (π_U.inverseImage ≫ d_U_inv) ⋙ homotopyCategoryULiftUp.{u + 2} C₀.1 ⋙
        mapHomotopyCategory d₀_fib ≅
      homotopyCategoryULiftUp.{u + 2} X ⋙ mapHomotopyCategory (L.map b_X_inv) ⋙
        mapHomotopyCategory (L.map p_U) ⋙ mapHomotopyCategory d₀_fib :=
    CategoryTheory.Functor.isoWhiskerRight K_nat.symm _ ≪≫
    (Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight
      (homotopyCategoryULiftUpNatIso (b_X_inv ≫ p_U) ≪≫
        CategoryTheory.Functor.isoWhiskerLeft (homotopyCategoryULiftUp.{u + 2} X)
          (eqToIso (congrArg (fun m ↦ mapHomotopyCategory m) (L.map_comp b_X_inv p_U)) ≪≫
            mapHomotopyCategoryCompIso (L.map b_X_inv) (L.map p_U)))
      (mapHomotopyCategory d₀_fib) ≪≫
    Functor.associator _ _ _ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (homotopyCategoryULiftUp.{u + 2} X) (Functor.associator _ _ _)
  let iso3 : homotopyCategoryULiftUp.{u + 2} X ⋙ mapHomotopyCategory (L.map b_X_inv) ⋙
        mapHomotopyCategory (L.map p_U) ⋙ mapHomotopyCategory d₀_fib ≅
      homotopyCategoryULiftUp.{u + 2} X ⋙ mapHomotopyCategory (L.map b_X_inv) ⋙
        mapHomotopyCategory (L.map p_t0') ⋙ mapHomotopyCategory (L.map F ≫ d₀_fib) :=
    CategoryTheory.Functor.isoWhiskerLeft (homotopyCategoryULiftUp.{u + 2} X)
      (CategoryTheory.Functor.isoWhiskerLeft (mapHomotopyCategory (L.map b_X_inv))
        (CategoryTheory.Functor.isoWhiskerRight (θ_P.symm ≪≫ θ_σ ≪≫ mapHomotopyCategoryCompIso (L.map p_t0') (L.map F))
          (mapHomotopyCategory d₀_fib) ≪≫
          Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (mapHomotopyCategory (L.map p_t0'))
            (mapHomotopyCategoryCompIso (L.map F) d₀_fib).symm))
  let iso4 : homotopyCategoryULiftUp.{u + 2} X ⋙ mapHomotopyCategory (L.map b_X_inv) ⋙
        mapHomotopyCategory (L.map p_t0') ⋙ mapHomotopyCategory (L.map F ≫ d₀_fib) ≅
      F_eqv.functor ⋙ mapHomotopyCategory g_Z :=
    CategoryTheory.Functor.isoWhiskerLeft (homotopyCategoryULiftUp.{u + 2} X)
      (CategoryTheory.Functor.isoWhiskerLeft (mapHomotopyCategory (L.map b_X_inv))
        (CategoryTheory.Functor.isoWhiskerLeft (mapHomotopyCategory (L.map p_t0'))
          (θ_F ≪≫ mapHomotopyCategoryCompIso d₁_fib g_Z))) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (homotopyCategoryULiftUp.{u + 2} X)
      (CategoryTheory.Functor.isoWhiskerLeft (mapHomotopyCategory (L.map b_X_inv)) (Functor.associator _ _ _).symm) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (homotopyCategoryULiftUp.{u + 2} X) (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight
      (CategoryTheory.Functor.isoWhiskerLeft (homotopyCategoryULiftUp.{u + 2} X)
        ((CategoryTheory.Functor.isoWhiskerRight
            ((mapHomotopyCategoryCompIso (L.map b_X_inv) (L.map p_t0')).symm ≪≫
              eqToIso (congrArg mapHomotopyCategory (L.map_comp b_X_inv p_t0').symm))
            (mapHomotopyCategory d₁_fib)) ≪≫
          (mapHomotopyCategoryCompIso (L.map (b_X_inv ≫ p_t0')) d₁_fib).symm))
      (mapHomotopyCategory g_Z)
  let θ_total : mapHomotopyCategory π_U.inverseImage ⋙ E.functor ≅
      F_eqv.functor ⋙ mapHomotopyCategory g_Z :=
    iso1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4
  let o_slice : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌ :=
    overcategoryVertex (Edge.id U)
  have hProj_o : (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).app (op ⦋0⦌) o_slice = U :=
    simplicialOvercategoryProjection_overcategoryVertex (Edge.id U)
  let e_total_src : Fib_U _⦋0⦌ := isoZ0.hom.app (op ⦋0⦌) a_g0_Z
  let i_left : HomotopyCategory.mk e_total_src ⟶ E.functor.obj (HomotopyCategory.mk o_slice) :=
    (mapHomotopyCategory isoZ0.hom).map iso_k0_Z.hom ≫
      eqToHom (by
        have h1 : isoZ0.hom.app (op ⦋0⦌) (d_U.app (op ⦋0⦌)
            (ULift.up (d_U_inv.app (op ⦋0⦌) o_slice) : (catInfinity.lift C₀) _⦋0⦌)) =
            d₀_fib.app (op ⦋0⦌) (ULift.up (d_U_inv.app (op ⦋0⦌) o_slice) : (catInfinity.lift C₀) _⦋0⦌) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hdU_eq_d0 (op ⦋0⦌)) _
        exact congrArg HomotopyCategory.mk h1)
  have : IsIso i_left := inferInstance
  have he_t0_iso' : IsIso (homMk e_t0) := he_t0_iso
  let i_right : F_eqv.functor.obj ((mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj (HomotopyCategory.mk o_slice)) ⟶
      HomotopyCategory.mk (d₁_fib.app (op ⦋0⦌) y₁_2s) :=
    eqToHom (congrArg (fun x ↦ F_eqv.functor.obj (HomotopyCategory.mk x)) hProj_o) ≫
      (mapHomotopyCategory d₁_fib).map (inv (homMk e_t0) ≫ eqToHom (congrArg HomotopyCategory.mk hat0_eq_y1))
  have : IsIso i_right := inferInstance
  have hMainEq : homMk e_total =
      i_left ≫
      (E.functor.map (adj₁.unit.app (HomotopyCategory.mk o_slice)) ≫
        θ_total.hom.app ((mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj (HomotopyCategory.mk o_slice))) ≫
      (mapHomotopyCategory g_Z).map i_right := by
    rw [he_total]
    have hNatTheta := θ_total.hom.naturality (eqToHom (congrArg HomotopyCategory.mk hProj_o))
    have hF_eq : F_eqv.functor.map (eqToHom (congrArg HomotopyCategory.mk hProj_o)) =
        eqToHom (congrArg (fun x ↦ F_eqv.functor.obj (HomotopyCategory.mk x)) hProj_o) :=
      CategoryTheory.eqToHom_map F_eqv.functor (congrArg HomotopyCategory.mk hProj_o)
    have hNatTheta' : θ_total.hom.app ((mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj (HomotopyCategory.mk o_slice)) ≫
        (mapHomotopyCategory g_Z).map (eqToHom (congrArg (fun x ↦ F_eqv.functor.obj (HomotopyCategory.mk x)) hProj_o)) =
        E.functor.map ((mapHomotopyCategory π_U.inverseImage).map (eqToHom (congrArg HomotopyCategory.mk hProj_o))) ≫
        θ_total.hom.app (HomotopyCategory.mk U) := by
      rw [← hF_eq]; exact hNatTheta.symm
    have hUnit_E : i_left ≫ E.functor.map (adj₁.unit.app (HomotopyCategory.mk o_slice)) ≫
        E.functor.map ((mapHomotopyCategory π_U.inverseImage).map (eqToHom (congrArg HomotopyCategory.mk hProj_o))) =
        (mapHomotopyCategory isoZ0.hom).map (iso_k0_Z.hom ≫ (mapHomotopyCategory d_U).map (homMk (edgeULiftUp δ_U))) ≫
        eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hdU_eq_d0 (op ⦋0⦌)) _)) ≫
        (mapHomotopyCategory d₀_fib).map ((homotopyCategoryULiftUp.{u + 2} C₀.1).map
          (K_nat.hom.app (HomotopyCategory.mk U))) ≫
        eqToHom (by rfl) := by
      dsimp only [i_left, E, homotopyCategoryEquivalenceOfCatEq, Functor.asEquivalence_functor,
        Functor.comp_map, Equivalence.trans_functor, Equivalence.symm_functor]
      rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      change (mapHomotopyCategory isoZ0.hom).map iso_k0_Z.hom ≫ eqToHom _ ≫
        (mapHomotopyCategory (L.map d_U_inv ≫ d₀_fib)).map ((homotopyCategoryULiftUp.{u + 2} _).map _) = _
      have hPushULift : (mapHomotopyCategory (L.map d_U_inv ≫ d₀_fib)).map
            ((homotopyCategoryULiftUp.{u + 2} _).map
              (adj₁.unit.app (HomotopyCategory.mk o_slice) ≫
                (mapHomotopyCategory π_U.inverseImage).map (eqToHom (congrArg HomotopyCategory.mk hProj_o)))) =
          (mapHomotopyCategory d₀_fib).map ((homotopyCategoryULiftUp.{u + 2} C₀.1).map
            ((mapHomotopyCategory d_U_inv).map
              (adj₁.unit.app (HomotopyCategory.mk o_slice) ≫
                (mapHomotopyCategory π_U.inverseImage).map (eqToHom (congrArg HomotopyCategory.mk hProj_o))))) := by
        rw [mapHomotopyCategory_comp_map_local]
        congr 1
        have hN := (homotopyCategoryULiftUpNatIso d_U_inv).hom.naturality
          (adj₁.unit.app (HomotopyCategory.mk o_slice) ≫
            (mapHomotopyCategory π_U.inverseImage).map (eqToHom (congrArg HomotopyCategory.mk hProj_o)))
        dsimp only [Functor.comp_map, homotopyCategoryULiftUpNatIso, Truncated.HomotopyCategory.mkNatIso,
          NatIso.ofComponents_hom_app, Iso.refl_hom, Functor.id_obj] at hN
        erw [Category.id_comp, Category.comp_id] at hN
        exact hN.symm
      have hPi_eq : (mapHomotopyCategory π_U.inverseImage).map (eqToHom (congrArg HomotopyCategory.mk hProj_o)) =
          eqToHom (congrArg (fun x ↦ (mapHomotopyCategory π_U.inverseImage).obj (HomotopyCategory.mk x)) hProj_o) :=
        CategoryTheory.eqToHom_map (mapHomotopyCategory π_U.inverseImage) (congrArg HomotopyCategory.mk hProj_o)
      rw [hPushULift, hPi_eq, ← hUnit_eq,
        Functor.map_comp (homotopyCategoryULiftUp.{u + 2} C₀.1),
        Functor.map_comp (mapHomotopyCategory d₀_fib)]
      have hStepD : (mapHomotopyCategory isoZ0.hom).map ((mapHomotopyCategory d_U).map (homMk (edgeULiftUp δ_U))) =
          eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hdU_eq_d0 (op ⦋0⦌)) _)) ≫
          (mapHomotopyCategory d₀_fib).map ((homotopyCategoryULiftUp.{u + 2} C₀.1).map (homMk δ_U)) ≫
          eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hdU_eq_d0 (op ⦋0⦌)) _).symm) := by
        rw [← mapHomotopyCategory_comp_map_local d_U isoZ0.hom]
        have key : ∀ {f g : catInfinity.lift C₀ ⟶ Fib_U} (hfg : f = g),
            (mapHomotopyCategory f).map (homMk (edgeULiftUp δ_U)) =
            eqToHom (by subst hfg; rfl) ≫
            (mapHomotopyCategory g).map ((homotopyCategoryULiftUp.{u + 2} C₀.1).map (homMk δ_U)) ≫
            eqToHom (by subst hfg; rfl) := by
          rintro _ _ rfl
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, homotopyCategoryULiftUp_map]
        exact key hdU_eq_d0
      rw [Functor.map_comp (mapHomotopyCategory isoZ0.hom), hStepD]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.comp_id, Category.id_comp]
    have hStepA_fib := congrArg (fun m ↦ (mapHomotopyCategory isoZ0.hom).map m) hStepA
    rw [Functor.map_comp (mapHomotopyCategory isoZ0.hom)] at hStepA_fib
    have hThetaU : (mapHomotopyCategory d₀_fib).map ((homotopyCategoryULiftUp.{u + 2} C₀.1).map
          (K_nat.hom.app (HomotopyCategory.mk U))) ≫
        θ_total.hom.app (HomotopyCategory.mk U) =
        (mapHomotopyCategory d₀_fib).map (θ_P.inv.app (HomotopyCategory.mk (ULift.up U')) ≫
          θ_σ.hom.app (HomotopyCategory.mk (ULift.up U'))) ≫
        θ_F.hom.app (HomotopyCategory.mk ((L.map p_t0').app (op ⦋0⦌) (ULift.up U'))) := by
      have hULiftNat_hom : ∀ {A B : SSet.{u + 1}} (f : A ⟶ B) (x : A.HomotopyCategory),
          (homotopyCategoryULiftUpNatIso.{u} f).hom.app x = 𝟙 _ := fun _ _ ↦ rfl
      have hULiftNat_inv : ∀ {A B : SSet.{u + 1}} (f : A ⟶ B) (x : A.HomotopyCategory),
          (homotopyCategoryULiftUpNatIso.{u} f).inv.app x = 𝟙 _ := fun _ _ ↦ rfl
      dsimp only [θ_total, iso1, iso2, iso3, iso4, E, F_eqv, Iso.trans_hom, Iso.symm_hom,
        CategoryTheory.Functor.isoWhiskerLeft_hom, CategoryTheory.Functor.isoWhiskerRight_hom,
        mapHomotopyCategoryCompIso, homotopyCategoryEquivalenceOfCatEq]
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.associator_hom_app, Functor.associator_inv_app,
        hULiftNat_hom, hULiftNat_inv, Functor.comp_map, Functor.comp_obj,
        Functor.asEquivalence_functor, Equivalence.symm_functor,
        CategoryTheory.eqToIso.hom, CategoryTheory.eqToIso.inv, eqToHom_app,
        CategoryTheory.Functor.map_id, Category.assoc, Category.id_comp, Category.comp_id,
        CategoryTheory.Functor.map_comp, eqToHom_refl]
      erw [Category.id_comp, Category.id_comp, Category.id_comp]
      have hK_cancel : (mapHomotopyCategory d₀_fib).map
            ((homotopyCategoryULiftUp.{u + 2} C₀.1).map (K_nat.hom.app (HomotopyCategory.mk U))) ≫
          (mapHomotopyCategory d₀_fib).map
            ((homotopyCategoryULiftUp.{u + 2} C₀.1).map (K_nat.inv.app (HomotopyCategory.mk U))) = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp (mapHomotopyCategory d₀_fib),
          ← CategoryTheory.Functor.map_comp (homotopyCategoryULiftUp.{u + 2} C₀.1),
          Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rw [reassoc_of% hK_cancel]
      rfl
    rw [show (mapHomotopyCategory g_Z).map i_right =
          (mapHomotopyCategory g_Z).map (eqToHom (congrArg (fun x ↦ F_eqv.functor.obj (HomotopyCategory.mk x)) hProj_o)) ≫
          (mapHomotopyCategory g_Z).map ((mapHomotopyCategory d₁_fib).map
            (inv (homMk e_t0) ≫ eqToHom (congrArg HomotopyCategory.mk hat0_eq_y1))) from
          CategoryTheory.Functor.map_comp _ _ _,
      Category.assoc (E.functor.map _), ← Category.assoc (θ_total.hom.app _), hNatTheta']
    simp only [Category.assoc]
    rw [reassoc_of% hUnit_E]
    simp only [eqToHom_refl, Category.id_comp]
    rw [← Category.assoc ((mapHomotopyCategory d₀_fib).map _), hThetaU,
      ← hStepA_fib, Category.assoc, Category.assoc]
    have hCancelP : (mapHomotopyCategory isoZ0.hom).map
          ((mapHomotopyCategory d_U).map (homMk e_UA ≫ θ_P.hom.app (HomotopyCategory.mk (ULift.up U')))) ≫
        eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hdU_eq_d0 (op ⦋0⦌)) _)) ≫
        (mapHomotopyCategory d₀_fib).map (θ_P.inv.app (HomotopyCategory.mk (ULift.up U'))) =
        eqToHom (congrArg HomotopyCategory.mk (hEvG_tgt.trans (congrArg (d₀_fib.app (op ⦋0⦌)) hu_B2s.symm))) ≫
        (mapHomotopyCategory d₀_fib).map (homMk e_UB) := by
      rw [← mapHomotopyCategory_comp_map_local d_U isoZ0.hom]
      have key : ∀ {f g : catInfinity.lift C₀ ⟶ Fib_U} (hfg : f = g)
          {x₁ x₂ : (catInfinity.lift C₀) _⦋0⦌} (hx : x₁ = x₂)
          (eA : Edge x₁ ((L.map p_U).app (op ⦋0⦌) (ULift.up U')))
          (eB : Edge x₂ ((L.map p_U).app (op ⦋0⦌) (ULift.up U'))) (he : eA.edge = eB.edge),
          (mapHomotopyCategory f).map (homMk eA ≫ θ_P.hom.app (HomotopyCategory.mk (ULift.up U'))) ≫
            eqToHom (by subst hfg; rfl) ≫
            (mapHomotopyCategory g).map (θ_P.inv.app (HomotopyCategory.mk (ULift.up U'))) =
          eqToHom (by subst hfg; subst hx; rfl) ≫ (mapHomotopyCategory g).map (homMk eB) := by
        rintro _ _ rfl _ _ rfl eA eB he
        have heEq : eA = eB := Edge.ext he; subst heEq
        rw [eqToHom_refl, Category.id_comp, ← Functor.map_comp, Category.assoc, Iso.hom_inv_id_app]
        erw [Category.comp_id]
        rw [eqToHom_refl, Category.id_comp]
      exact key hdU_eq_d0 hu_AB e_UA e_UB (show e_UA.edge = e_UB.edge from he_U_same)
    dsimp only [U'] at hCancelP ⊢
    rw [Functor.map_comp ((mapHomotopyCategory d₀_fib))]
    simp only [Category.assoc]
    rw [reassoc_of% hCancelP,
      ← Category.assoc ((mapHomotopyCategory d₀_fib).map (homMk e_UB)),
      ← Functor.map_comp (mapHomotopyCategory d₀_fib), hStepB,
      Functor.map_comp (mapHomotopyCategory d₀_fib)]
    simp only [Category.assoc]
    have hNatF := θ_F.hom.naturality (inv (homMk e_t0) ≫ eqToHom (congrArg HomotopyCategory.mk hat0_eq_y1))
    have hNatF' : (mapHomotopyCategory d₀_fib).map ((mapHomotopyCategory (L.map F)).map
          (inv (homMk e_t0) ≫ eqToHom (congrArg HomotopyCategory.mk hat0_eq_y1))) ≫
        θ_F.hom.app (HomotopyCategory.mk y₁_2s) =
        θ_F.hom.app (HomotopyCategory.mk ((L.map p_t0').app (op ⦋0⦌) (ULift.up U'))) ≫
        (mapHomotopyCategory g_Z).map ((mapHomotopyCategory d₁_fib).map
          (inv (homMk e_t0) ≫ eqToHom (congrArg HomotopyCategory.mk hat0_eq_y1))) := by
      simpa only [mapHomotopyCategory_comp_map_local] using hNatF
    rw [← hNatF', ← Category.assoc ((mapHomotopyCategory d₀_fib).map ((mapHomotopyCategory (L.map F)).map (homMk e_t0))),
      ← Functor.map_comp (mapHomotopyCategory d₀_fib),
      ← Functor.map_comp (mapHomotopyCategory (L.map F)),
      ← Category.assoc (homMk e_t0), IsIso.hom_inv_id, Category.id_comp,
      ← Category.assoc ((mapHomotopyCategory d₀_fib).map (homMk e_γ_B)),
      ← Functor.map_comp (mapHomotopyCategory d₀_fib)]
    have hγEq : homMk e_γ_B ≫ (mapHomotopyCategory (L.map F)).map (eqToHom (congrArg HomotopyCategory.mk hat0_eq_y1)) =
        eqToHom (congrArg HomotopyCategory.mk hu_B2s) ≫ homMk e_γ_2s := by
      have key : ∀ {x₁ x₂ : (catInfinity.lift C₀) _⦋0⦌} {z₁ z₂ : (catInfinity.lift C₁) _⦋0⦌}
          (hx : x₁ = x₂) (hz : z₁ = z₂)
          (f₁ : Edge x₁ ((L.map F).app (op ⦋0⦌) z₁)) (f₂ : Edge x₂ ((L.map F).app (op ⦋0⦌) z₂)),
          f₁.edge = f₂.edge →
          homMk f₁ ≫ (mapHomotopyCategory (L.map F)).map (eqToHom (congrArg HomotopyCategory.mk hz)) =
          eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk f₂ := by
        rintro _ _ _ _ rfl rfl f₁ f₂ h
        simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
        exact congrArg homMk (Edge.ext h)
      exact key hu_B2s hat0_eq_y1 e_γ_B e_γ_2s he_γ_same
    have hd0_eq : (mapHomotopyCategory d₀_fib).map (eqToHom (congrArg HomotopyCategory.mk hu_B2s)) =
        eqToHom (congrArg (fun x ↦ (mapHomotopyCategory d₀_fib).obj (HomotopyCategory.mk x)) hu_B2s) :=
      CategoryTheory.eqToHom_map (mapHomotopyCategory d₀_fib) (congrArg HomotopyCategory.mk hu_B2s)
    rw [hγEq, Functor.map_comp, hd0_eq, he_evG_0_hom]
    simp only [Category.assoc, eqToHom_trans_assoc]
  have hAdjIso0 : IsIso ((adj₂.homEquiv (E.functor.obj (HomotopyCategory.mk o_slice))
        (F_eqv.functor.obj ((mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj (HomotopyCategory.mk o_slice)))).symm
      (E.functor.map (adj₁.unit.app (HomotopyCategory.mk o_slice)) ≫
        θ_total.hom.app ((mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj (HomotopyCategory.mk o_slice)))) :=
    isIso_homEquiv_symm_of_two_adjunctions_and_natIso adj₁ adj₂ E F_eqv θ_total (HomotopyCategory.mk o_slice)
  rw [hMainEq]
  exact isIso_homEquiv_symm_of_comp_isos adj₂ i_left i_right _ hAdjIso0

set_option maxHeartbeats 1200000 in
/-- Opaque helper for `isInitial_E_U_LTop_of_twoSimplex`: identifies `e_evG_Z ≫ pullback.fst`
with `lift (const g₀) (𝟙 Δ[1]) ≫ ev_G` without unfolding `componentSubcomplex`. -/
private theorem evG_Z_fst_from_square {S : SSet.{u + 2}}
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (s : S ⟶ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).left)
    (hs : s ≫ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).hom = 𝟙 S)
    (G : SSet.{u + 2})
    (ι_G : G ⟶ pullback s (coefficientRestrictionMap
      (SSet.uliftFunctor.{u + 2, u + 1}.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z).left)
    (g₀ : G _⦋0⦌) (v : S _⦋0⦌)
    (hg₀_fst : (pullback.fst s (coefficientRestrictionMap
      (SSet.uliftFunctor.{u + 2, u + 1}.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z).left).app
      (op ⦋0⦌) (ι_G.app (op ⦋0⦌) g₀) = v)
    (e_K : (Δ[1] : SSet.{u + 2}) ⟶ pullback
      (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)).hom
      (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S))
    (he_K_0 : (stdSimplex.δ (1 : Fin 2) ≫ e_K) ≫
        pullback.fst (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)).hom
          (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) =
      SSet.const ((pullback.snd s (coefficientRestrictionMap
        (SSet.uliftFunctor.{u + 2, u + 1}.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z).left).app
        (op ⦋0⦌) (ι_G.app (op ⦋0⦌) g₀)))
    (ev_G : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ Z.left.obj)
    (hevG_fib_v :
      let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
      let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
      let d₀ : Q_1 ⟶ Q_0 := coefficientRestrictionMap
        (SSet.uliftFunctor.{u + 2, u + 1}.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
      let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
      let p_G : G ⟶ S := ι_G ≫ pullback.fst s d₀.left
      (pullback.fst p_G b ▷ (Δ[1] : SSet.{u + 2})) ≫ ev_G =
        (β_ (pullback p_G b) (Δ[1] : SSet.{u + 2})).hom ≫
        ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ pullback p_G b) ≫
        MonoidalClosed.uncurry (pullback.lift (pullback.fst p_G b ≫ ι_G ≫ pullback.snd s d₀.left)
          (pullback.snd p_G b)
          (by
            calc (pullback.fst p_G b ≫ ι_G ≫ pullback.snd s d₀.left) ≫ Q_1.hom
                = pullback.fst p_G b ≫ ι_G ≫ pullback.snd s d₀.left ≫ (d₀.left ≫ Q_0.hom) := by
                    rw [Over.w d₀]; simp only [Category.assoc]
              _ = pullback.fst p_G b ≫ ι_G ≫ (pullback.fst s d₀.left ≫ s) ≫ Q_0.hom := by
                    rw [← Category.assoc (pullback.snd s d₀.left), ← pullback.condition]
              _ = (pullback.fst p_G b ≫ p_G) ≫ 𝟙 S := by
                    rw [Category.assoc (pullback.fst s d₀.left), hs]; simp only [Category.assoc, p_G]
              _ = pullback.snd p_G b ≫ b := by
                    rw [Category.comp_id]; exact pullback.condition) ≫
          (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
          (equivalenceCore _).ι) ≫
        (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom)
    (e_evG : (Δ[1] : SSet.{u + 2}) ⟶
      (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj)
    (he_evG : e_evG =
      lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[1] : SSet.{u + 2})) ≫
      MonoidalClosed.uncurry (e_K ≫
        (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ
          (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)).hom ≫
        (equivalenceCore _).ι)) :
    e_evG ≫ (pullback.fst Z.hom (MarkedSSet.sharp.map (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S))).hom =
      lift (SSet.const g₀) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ ev_G := by
  let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
  let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
  let d₀ : Q_1 ⟶ Q_0 := coefficientRestrictionMap
    (SSet.uliftFunctor.{u + 2, u + 1}.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
  let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
  let p_G : G ⟶ S := ι_G ≫ pullback.fst s d₀.left
  let g₀_fib : (pullback p_G b) _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (SSet.const g₀) (𝟙 _)
    (by rw [SSet.const_comp, Category.id_comp]; exact congrArg SSet.const hg₀_fst))
  have hG0 : (pullback.fst p_G b).app (op ⦋0⦌) g₀_fib = g₀ := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hδ1_eK : stdSimplex.δ (1 : Fin 2) ≫ e_K =
      SSet.const g₀_fib ≫
      pullback.lift (pullback.fst p_G b ≫ ι_G ≫ pullback.snd s d₀.left) (pullback.snd p_G b)
        (by
          calc (pullback.fst p_G b ≫ ι_G ≫ pullback.snd s d₀.left) ≫ Q_1.hom
              = pullback.fst p_G b ≫ ι_G ≫ pullback.snd s d₀.left ≫ (d₀.left ≫ Q_0.hom) := by
                  rw [Over.w d₀]; simp only [Category.assoc]
            _ = pullback.fst p_G b ≫ ι_G ≫ (pullback.fst s d₀.left ≫ s) ≫ Q_0.hom := by
                  rw [← Category.assoc (pullback.snd s d₀.left), ← pullback.condition]
            _ = (pullback.fst p_G b ≫ p_G) ≫ 𝟙 S := by
                  rw [Category.assoc (pullback.fst s d₀.left), hs]; simp only [Category.assoc, p_G]
            _ = pullback.snd p_G b ≫ b := by
                  rw [Category.comp_id]; exact pullback.condition) := by
    apply pullback.hom_ext
    · rw [he_K_0, Category.assoc, pullback.lift_fst, ← Category.assoc (SSet.const g₀_fib),
        SSet.const_comp, hG0, SSet.const_comp]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPre := congrArg (fun m ↦ lift (SSet.const g₀_fib) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ m) hevG_fib_v
  have hLhsPre : lift (SSet.const g₀_fib) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      (pullback.fst p_G b ▷ (Δ[1] : SSet.{u + 2})) ≫ ev_G =
      lift (SSet.const g₀) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ ev_G := by
    rw [← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp, hG0, lift_fst]
    · simp
  rw [hLhsPre] at hPre
  rw [hPre, he_evG]
  have hAssoc : ∀ {A B C D E F : SSet.{u + 2}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (k : D ⟶ E) (m : E ⟶ F),
      f ≫ g ≫ h ≫ k ≫ m = (f ≫ g ≫ h ≫ k) ≫ m := by
    intros; simp only [Category.assoc]
  rw [hAssoc]
  refine congrArg (· ≫ (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom) ?_
  have hNatL : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[1] : SSet.{u + 2})) =
      lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[0] : SSet.{u + 2})) ≫
        ((catInfinity.lift qcArrow.{u}) ◁ stdSimplex.δ (1 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hNatR : lift (SSet.const g₀_fib) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      (β_ (pullback p_G b) (Δ[1] : SSet.{u + 2})).hom ≫
      ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ pullback p_G b) =
      lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[0] : SSet.{u + 2})) ≫
        ((catInfinity.lift qcArrow.{u}) ◁ SSet.const g₀_fib) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  rw [← Category.assoc, hNatL, Category.assoc, Category.assoc, ← uncurry_natural_left,
    ← Category.assoc (stdSimplex.δ (1 : Fin 2)), hδ1_eK,
    Category.assoc (SSet.const g₀_fib), uncurry_natural_left,
    ← Category.assoc ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ (Δ[0] : SSet.{u + 2})),
    ← Category.assoc (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0))),
    ← hNatR]
  simp only [Category.assoc]
  rfl

set_option maxHeartbeats 1200000 in
/-- Opaque assembly of the final 2-out-of-3 step in `isInitial_E_U_LTop_of_twoSimplex`:
keeping `G`, `p_G`, `g₀` opaque avoids unfolding `componentSubcomplex` during `Θ_M` / `H_Ψ` rewrites. -/
private theorem isIso_psi_from_theta_H_Psi
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U t₀ : X _⦋0⦌) (ht₀ : IsFinal X t₀)
    (e_S : (Δ[1] : SSet.{u + 2}) ⟶ sliceBase X)
    (_he0 : edgeVertex e_S 0 = ULift.up U) (he1 : edgeVertex e_S 1 = ULift.up t₀)
    (K_t : sliceBase X ⊗ (Δ[1] : SSet.{u + 2}) ⟶ sliceBase X)
    (heS_eq : e_S = lift (SSet.const (ULift.up U)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ K_t)
    (s₀ : sliceBase X ⟶ SSet.uliftFunctor.{u + 2, u + 1}.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X))
    (γ_M : (Δ[1] : SSet.{u + 2}) ⟶ (IntervalCorrespondence.ofEdge
      (SSet.uliftFunctor.{u + 2, u + 1}.map (targetEval X)) e_S).total)
    (hγM_fst : γ_M ≫ pullback.fst (SSet.uliftFunctor.{u + 2, u + 1}.map (targetEval X)) e_S = e_S ≫ s₀)
    (hγM_snd : γ_M ≫ pullback.snd (SSet.uliftFunctor.{u + 2, u + 1}.map (targetEval X)) e_S = 𝟙 _)
    {G : SSet.{u + 2}} (p_G : G ⟶ sliceBase X) (g₀ : G _⦋0⦌)
    (hg₀_fst : p_G.app (op ⦋0⦌) g₀ = ULift.up U)
    (ev_G : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶
      SSet.uliftFunctor.{u + 2, u + 1}.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X))
    (Θ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶
      SSet.uliftFunctor.{u + 2, u + 1}.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X))
    (W'_L : (sliceBase X) _⦋0⦌)
    (Ψ : G ⟶ fixedTargetArrowFiber (SSet.const W'_L : (Δ[0] : SSet.{u + 2}) ⟶ sliceBase X))
    (H_Ψ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶ sliceBase X)
    (hΘ_proj : Θ ≫ SSet.uliftFunctor.{u + 2, u + 1}.map (targetEval X) =
      (G ◁ stdSimplex.σ (0 : Fin 2)) ≫ (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t)
    (hΘ_2 : (G ◁ stdSimplex.δ (2 : Fin 3)) ≫ Θ = ev_G)
    (hΘ_0 : (G ◁ stdSimplex.δ (0 : Fin 3)) ≫ Θ = (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀)
    (hHΨ_0 : (G ◁ stdSimplex.δ (0 : Fin 3)) ≫ H_Ψ =
      (β_ G (Δ[1] : SSet.{u + 2})).hom ≫
        MonoidalClosed.uncurry (Ψ ≫ pullback.fst (arrowEndpoint (sliceBase X) 1) (SSet.const W'_L)))
    (hHΨ_1 : (G ◁ stdSimplex.δ (1 : Fin 3)) ≫ H_Ψ =
      (G ◁ stdSimplex.δ (1 : Fin 3)) ≫ Θ ≫ SSet.uliftFunctor.{u + 2, u + 1}.map (arrowEndpoint X 0))
    (hHΨ_2_iso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const g₀) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ ((G ◁ stdSimplex.δ (2 : Fin 3)) ≫ H_Ψ)))))) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let pT := L.map (targetEval X)
    let M_Z := IntervalCorrespondence.ofEdge pT e_S
    haveI := hX.quasicategory_ambient
    haveI : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
    haveI : InnerFibration pT :=
      (isCartesianFibration_ulift (isCartesianFibration_targetEval hX)).innerFibration
    haveI : InnerFibration M_Z.projection :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pT e_S)
        (isCartesianFibration_ulift (isCartesianFibration_targetEval hX))).innerFibration
    haveI : InnerFibration (pullback.snd pT (edgeEndpointPoint e_S 0)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pT _)
        (isCartesianFibration_ulift (isCartesianFibration_targetEval hX))).innerFibration
    haveI : InnerFibration (pullback.snd pT (edgeEndpointPoint e_S 1)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pT _)
        (isCartesianFibration_ulift (isCartesianFibration_targetEval hX))).innerFibration
    haveI : M_Z.total.Quasicategory := quasicategory_of_innerFibration M_Z.projection
    haveI : (pullback pT (edgeEndpointPoint e_S 0)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd pT (edgeEndpointPoint e_S 0))
    haveI : (pullback pT (edgeEndpointPoint e_S 1)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd pT (edgeEndpointPoint e_S 1))
    haveI : IsIso M_Z.source :=
      inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso pT e_S 0).inv)
    haveI : IsIso M_Z.target :=
      inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso pT e_S 1).inv)
    ∀ {f_Z : pullback pT (edgeEndpointPoint e_S 0) ⟶ pullback pT (edgeEndpointPoint e_S 1)}
      {g_Z : pullback pT (edgeEndpointPoint e_S 1) ⟶ pullback pT (edgeEndpointPoint e_S 0)}
      (K_Z : M_Z.Cylinder M_Z.sourceInclusion (f_Z ≫ M_Z.targetInclusion))
      (hK_Z : ∀ x, IsCocartesianEdge M_Z.projection (IntervalCorrespondence.intervalEdge x ≫ K_Z.hom))
      (J_Z : M_Z.Cylinder (g_Z ≫ M_Z.sourceInclusion) M_Z.targetInclusion)
      (hJ_Z : ∀ y, IsCartesianEdge M_Z.projection (IntervalCorrespondence.intervalEdge y ≫ J_Z.hom))
      {Z_U : SSet.{u + 2}}
      (isoZ0 : Z_U ≅ pullback pT (edgeEndpointPoint e_S 0))
      (f_ZU : Z_U ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X))
      (_hisoZ0_fst : isoZ0.hom ≫ pullback.fst pT (edgeEndpointPoint e_S 0) = f_ZU)
      {a_g0_Z u_Z : Z_U _⦋0⦌} (e_evG_Z : Edge a_g0_Z u_Z)
      (_hevG_Z_fst : SSet.yonedaEquiv.symm e_evG_Z.edge ≫ f_ZU =
        lift (SSet.const g₀) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ ev_G)
      {y₀ : (pullback pT (edgeEndpointPoint e_S 0)) _⦋0⦌}
      {x₁ : (pullback pT (edgeEndpointPoint e_S 1)) _⦋0⦌}
      (e_evG_0 : Edge (isoZ0.hom.app (op ⦋0⦌) a_g0_Z) y₀)
      (_he_evG_0_edge : e_evG_0.edge = (e_evG_Z.map isoZ0.hom).edge)
      (e_M_2s : Edge (M_Z.sourceInclusion.app (op ⦋0⦌) y₀) (M_Z.targetInclusion.app (op ⦋0⦌) x₁))
      (_heM_2s_eq : SSet.yonedaEquiv.symm e_M_2s.edge = γ_M)
      (e_total : Edge (isoZ0.hom.app (op ⦋0⦌) a_g0_Z) (g_Z.app (op ⦋0⦌) x₁)),
      (mapHomotopyCategory M_Z.sourceInclusion).map (homMk e_evG_0) ≫ homMk e_M_2s =
        (mapHomotopyCategory M_Z.sourceInclusion).map (homMk e_total) ≫ homMk (J_Z.edge x₁) →
      IsIso (((IntervalCorrespondence.homotopyAdjunction K_Z hK_Z J_Z hJ_Z).homEquiv
        (HomotopyCategory.mk (isoZ0.hom.app (op ⦋0⦌) a_g0_Z))
        (HomotopyCategory.mk x₁)).symm (homMk e_total)) →
      IsIso (homMk (Edge.mk' (fixedTargetArrowSimplex (Ψ.app (op ⦋0⦌) g₀)))) := by
  intro L pT M_Z f_Z g_Z K_Z hK_Z J_Z hJ_Z Z_U isoZ0 f_ZU hisoZ0_fst a_g0_Z u_Z e_evG_Z
    hevG_Z_fst y₀ x₁ e_evG_0 he_evG_0_edge e_M_2s heM_2s_eq e_total hM_eq hAdjIso
  let S := sliceBase X
  have := hX.quasicategory_ambient
  have : S.Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  let Θ_g0 : (Δ[2] : SSet.{u + 2}) ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) :=
    lift (SSet.const g₀) (𝟙 (Δ[2] : SSet.{u + 2})) ≫ Θ
  have hΘg0_proj : Θ_g0 ≫ pT = stdSimplex.σ (0 : Fin 2) ≫ e_S := by
    dsimp only [Θ_g0, pT]
    rw [Category.assoc, hΘ_proj, heS_eq, ← Category.assoc, ← Category.assoc,
      ← Category.assoc (stdSimplex.σ (0 : Fin 2))]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc, lift_fst_assoc,
        SSet.const_comp, hg₀_fst, Category.assoc, lift_fst, SSet.comp_const]
    · simp
  let Θ_M : (Δ[2] : SSet.{u + 2}) ⟶ M_Z.total :=
    pullback.lift Θ_g0 (stdSimplex.σ (0 : Fin 2)) hΘg0_proj
  have hΘM_δ0 : stdSimplex.δ (0 : Fin 3) ≫ Θ_M = γ_M := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hγM_fst]
      dsimp only [Θ_g0]
      have hComm : stdSimplex.δ (0 : Fin 3) ≫ lift (SSet.const g₀) (𝟙 (Δ[2] : SSet.{u + 2})) =
          lift (SSet.const g₀) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ (G ◁ stdSimplex.δ (0 : Fin 3)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← Category.assoc, hComm, Category.assoc, hΘ_0, ← Category.assoc]
      have hLiftP : lift (SSet.const g₀) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ (p_G ▷ (Δ[1] : SSet.{u + 2})) =
          lift (SSet.const (ULift.up U)) (𝟙 (Δ[1] : SSet.{u + 2})) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp, lift_fst, hg₀_fst]
        · simp
      rw [hLiftP, ← Category.assoc, ← heS_eq]
    · rw [Category.assoc, pullback.lift_snd, hγM_snd]
      change stdSimplex.map (SimplexCategory.δ (Fin.castSucc (0 : Fin 2))) ≫
        stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = _
      rw [← stdSimplex.map_comp, SimplexCategory.δ_comp_σ_self (i := (0 : Fin 2)),
        CategoryTheory.Functor.map_id]
  have hΘM_δ2 : stdSimplex.δ (2 : Fin 3) ≫ Θ_M =
      SSet.yonedaEquiv.symm e_evG_0.edge ≫ M_Z.sourceInclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      have hSrcFst : M_Z.sourceInclusion ≫ pullback.fst pT e_S = pullback.fst pT (edgeEndpointPoint e_S 0) := by
        dsimp only [M_Z, IntervalCorrespondence.ofEdge, IntervalCorrespondence.sourceInclusion]
        rw [Category.assoc, Iso.inv_comp_eq]
        exact (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst pT e_S 0).symm
      rw [hSrcFst, he_evG_0_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
        hisoZ0_fst, hevG_Z_fst]
      dsimp only [Θ_g0]
      have hComm : stdSimplex.δ (2 : Fin 3) ≫ lift (SSet.const g₀) (𝟙 (Δ[2] : SSet.{u + 2})) =
          lift (SSet.const g₀) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ (G ◁ stdSimplex.δ (2 : Fin 3)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← Category.assoc, hComm, Category.assoc, hΘ_2]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      have hSrcSnd : M_Z.sourceInclusion ≫ pullback.snd pT e_S =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        dsimp only [M_Z, IntervalCorrespondence.ofEdge, IntervalCorrespondence.sourceInclusion]
        rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      rw [hSrcSnd, SSet.comp_const]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  let θ_M : Edge (M_Z.sourceInclusion.app (op ⦋0⦌) (isoZ0.hom.app (op ⦋0⦌) a_g0_Z))
      (M_Z.targetInclusion.app (op ⦋0⦌) x₁) :=
    Edge.mk (M_Z.total.δ (1 : Fin 3) (SSet.yonedaEquiv Θ_M))
      (by
        have h1 := ConcreteCategory.congr_hom
          (M_Z.total.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl) (SSet.yonedaEquiv Θ_M)
        change M_Z.total.δ 1 (M_Z.total.δ 2 (SSet.yonedaEquiv Θ_M)) =
          M_Z.total.δ 1 (M_Z.total.δ 1 (SSet.yonedaEquiv Θ_M)) at h1
        have h2 : M_Z.total.δ (2 : Fin 3) (SSet.yonedaEquiv Θ_M) =
            (e_evG_0.map M_Z.sourceInclusion).edge := by
          rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hΘM_δ2, Edge.map_edge, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply]
        rw [h2] at h1; exact h1.symm.trans (e_evG_0.map M_Z.sourceInclusion).src_eq)
      (by
        have h1 := ConcreteCategory.congr_hom
          (M_Z.total.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl) (SSet.yonedaEquiv Θ_M)
        change M_Z.total.δ 0 (M_Z.total.δ 1 (SSet.yonedaEquiv Θ_M)) =
          M_Z.total.δ 0 (M_Z.total.δ 0 (SSet.yonedaEquiv Θ_M)) at h1
        have h0 : M_Z.total.δ (0 : Fin 3) (SSet.yonedaEquiv Θ_M) = e_M_2s.edge := by
          rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hΘM_δ0, ← heM_2s_eq, Equiv.apply_symm_apply]
        rw [h0] at h1; exact h1.trans e_M_2s.tgt_eq)
  have hθM_comp : homMk θ_M =
      (mapHomotopyCategory M_Z.sourceInclusion).map (homMk e_evG_0) ≫ homMk e_M_2s := by
    have hComp : Edge.CompStruct (e_evG_0.map M_Z.sourceInclusion) e_M_2s θ_M :=
      ⟨SSet.yonedaEquiv Θ_M,
        by
          change M_Z.total.δ (2 : Fin 3) (SSet.yonedaEquiv Θ_M) = (e_evG_0.map M_Z.sourceInclusion).edge
          rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hΘM_δ2, Edge.map_edge, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply],
        by
          change M_Z.total.δ (0 : Fin 3) (SSet.yonedaEquiv Θ_M) = e_M_2s.edge
          rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hΘM_δ0, ← heM_2s_eq, Equiv.apply_symm_apply],
        rfl⟩
    exact (HomotopyCategory.homMk_comp_homMk hComp).symm
  have hθM_fac : homMk θ_M =
      (mapHomotopyCategory M_Z.sourceInclusion).map (homMk e_total) ≫ homMk (J_Z.edge x₁) :=
    hθM_comp.trans hM_eq
  have hθM_iso : IsIso (homMk (θ_M.map (pullback.fst pT e_S ≫ L.map (arrowEndpoint X 0)))) :=
    (isIso_arrowEndpoint_zero_iff_homEquiv_symm_ulift hX t₀ ht₀ e_S he1 K_Z hK_Z J_Z hJ_Z
      e_total θ_M hθM_fac).2 hAdjIso
  let σ_Ψ : (Δ[2] : SSet.{u + 2}) ⟶ S := lift (SSet.const g₀) (𝟙 (Δ[2] : SSet.{u + 2})) ≫ H_Ψ
  have hσΨ_δ2 : IsIso (homMk (Edge.mk' (S.δ (2 : Fin 3) (SSet.yonedaEquiv σ_Ψ)))) := by
    have hEdge : (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const g₀) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
        ((G ◁ stdSimplex.δ (2 : Fin 3)) ≫ H_Ψ)))).edge =
        (Edge.mk' (S.δ (2 : Fin 3) (SSet.yonedaEquiv σ_Ψ))).edge := by
      change SSet.yonedaEquiv _ = S.δ (2 : Fin 3) (SSet.yonedaEquiv σ_Ψ)
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
      dsimp only [σ_Ψ]
      refine congrArg SSet.yonedaEquiv ?_
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ H_Ψ) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    exact isIso_homMk_of_edge_eq _ _ hEdge hHΨ_2_iso
  have hσΨ_δ1 : IsIso (homMk (Edge.mk' (S.δ (1 : Fin 3) (SSet.yonedaEquiv σ_Ψ)))) := by
    have hEdge : (θ_M.map (pullback.fst pT e_S ≫ L.map (arrowEndpoint X 0))).edge =
        (Edge.mk' (S.δ (1 : Fin 3) (SSet.yonedaEquiv σ_Ψ))).edge := by
      change (θ_M.map _).edge = S.δ (1 : Fin 3) (SSet.yonedaEquiv σ_Ψ)
      rw [Edge.map_edge]
      change (pullback.fst pT e_S ≫ L.map (arrowEndpoint X 0)).app (op ⦋1⦌)
          (M_Z.total.δ (1 : Fin 3) (SSet.yonedaEquiv Θ_M)) =
        S.δ (1 : Fin 3) (SSet.yonedaEquiv σ_Ψ)
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
      dsimp only [M_Z, IntervalCorrespondence.ofEdge]
      have hFst : Θ_M ≫ pullback.fst pT e_S = Θ_g0 := pullback.lift_fst _ _ _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, ← Category.assoc Θ_M, hFst]
      refine congrArg SSet.yonedaEquiv ?_
      have hComm : stdSimplex.δ (1 : Fin 3) ≫ lift (SSet.const g₀) (𝟙 (Δ[2] : SSet.{u + 2})) =
          lift (SSet.const g₀) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ (G ◁ stdSimplex.δ (1 : Fin 3)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      dsimp only [Θ_g0, σ_Ψ]
      rw [← Category.assoc (stdSimplex.δ (1 : Fin 3)), ← Category.assoc (stdSimplex.δ (1 : Fin 3)),
        ← Category.assoc (stdSimplex.δ (1 : Fin 3)), hComm]
      simp only [Category.assoc, hHΨ_1]
      rfl
    exact isIso_homMk_of_edge_eq _ _ hEdge hθM_iso
  have hσΨ_δ0 : IsIso (homMk (Edge.mk' (S.δ (0 : Fin 3) (SSet.yonedaEquiv σ_Ψ)))) :=
    isIso_δ0_of_twoSimplex σ_Ψ hσΨ_δ2 hσΨ_δ1
  have hΨ_edge : (Edge.mk' (S.δ (0 : Fin 3) (SSet.yonedaEquiv σ_Ψ))).edge =
      (Edge.mk' (fixedTargetArrowSimplex (Ψ.app (op ⦋0⦌) g₀))).edge := by
    change S.δ (0 : Fin 3) (SSet.yonedaEquiv σ_Ψ) = fixedTargetArrowSimplex (Ψ.app (op ⦋0⦌) g₀)
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [σ_Ψ, fixedTargetArrowSimplex]
    refine congrArg SSet.yonedaEquiv ?_
    have hComm : stdSimplex.δ (0 : Fin 3) ≫ lift (SSet.const g₀) (𝟙 (Δ[2] : SSet.{u + 2})) =
        lift (SSet.const g₀) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ (G ◁ stdSimplex.δ (0 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have hY : SSet.yonedaEquiv.symm (Ψ.app (op ⦋0⦌) g₀) ≫ pullback.fst (arrowEndpoint S 1) (SSet.const W'_L) =
        SSet.const g₀ ≫ Ψ ≫ pullback.fst (arrowEndpoint S 1) (SSet.const W'_L) := by
      rw [SSet.yonedaEquiv_symm_zero, ← Category.assoc, ← SSet.const_comp]
    have hRhs : lift (𝟙 (Δ[1] : SSet.{u + 2})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2})) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (Ψ.app (op ⦋0⦌) g₀) ≫
          pullback.fst (arrowEndpoint S 1) (SSet.const W'_L)) =
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2})) ≫
          ((Δ[1] : SSet.{u + 2}) ◁ SSet.const g₀)) ≫
        MonoidalClosed.uncurry (Ψ ≫ pullback.fst (arrowEndpoint S 1) (SSet.const W'_L)) := by
      rw [hY, uncurry_natural_left, ← Category.assoc]
    rw [← Category.assoc, hComm, Category.assoc, hHΨ_0, ← Category.assoc, hRhs]
    refine congrArg (· ≫ MonoidalClosed.uncurry (Ψ ≫ pullback.fst (arrowEndpoint S 1) (SSet.const W'_L))) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  exact isIso_homMk_of_edge_eq _ _ hΨ_edge hσΨ_δ0


end Step3dAssembly

end

end HigherToposTheory.EtaleSliceFullFaithfulness
