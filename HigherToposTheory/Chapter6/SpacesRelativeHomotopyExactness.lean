module

public import HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
public import HigherToposTheory.Chapter6.SpacesArrowConeComparison
public import HigherToposTheory.Chapter6.OriginalHemisphereSpacesExactness
public import HigherToposTheory.Chapter6.OriginalHemisphereLongExactSequence
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.SpacesArrowExactnessModel
import all HigherToposTheory.Chapter6.SpacesArrowConeComparison
import all HigherToposTheory.Chapter6.OriginalHemisphereSpacesExactness
import all HigherToposTheory.Chapter6.OriginalHemisphereLongExactSequence
import all HigherToposTheory.Chapter6.OriginalHemisphereKanExactness
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.MonomorphismFactorization
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SpacesPullbacks
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SpacesSliceConnectivity
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter5.CompactFilteredLifts
import HigherToposTheory.Chapter2.OvercategoryRightFibration

/-!
# Exactness of the relative homotopy sequence in `spaces.{u}` (HTT Remark 6.5.1.5)

This module proves exactness of `RelativeHomotopySeq f` at all three positions in
`pointSlice spaces.{u} x` for every morphism `f : Edge x y` in `spaces.{u}`:

1. **Fibrewise exactness criterion (`isExactPointedPair_pointSlice_spaces_of_fiberwise`)**:
   a composite-vanishing pointed pair `A --α--> B --β--> C` in `pointSlice spaces.{u} x` with
   `0`-truncated target `C.obj` is exact (`IsExactPointedPair α β`) whenever it is exact on
   `π₀` of every homotopy fibre `pointSliceFiber _ b`.
2. **Kan fibrations (`isExact_of_fibration`)**: combining `SpacesArrowExactnessModel`,
   `SpacesArrowConeComparison`, and `strictKan_longExactSequence`, every
   `RelativeHomotopySeq (spacesEdgeOfHom p)` for a Kan fibration `p : X ⟶ Y` in `KanCat.{u}`
   is exact at all three positions in every degree `n : ℕ`.
-/

open CategoryTheory Limits Opposite SSet SSet.HomotopyCategory HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherToposTheory HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.RelativeHomotopySequence

noncomputable section

local instance : ModelCategory SSet.{u + 1} := kanQuillenModelCategory
local instance : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint

/-! ### Section 1: Monomorphism cancellation and fibrewise exactness in `pointSlice spaces.{u} x` -/

section FiberwiseExactness

private theorem exists_edge_homMk_eq {C : SSet.{v}} [C.Quasicategory] {a b : C _⦋0⦌}
    (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    ∃ e : Edge a b, homMk e = f :=
  exists_edge_of_homotopyCategory_hom f

private theorem yonedaEquiv_symm_edge_id' {C : SSet.{v}} (y : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id y).edge = SSet.const y := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact Fin.eq_zero _
  change C.map (SimplexCategory.σ (0 : Fin 1)).op y = C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y
  rw [hσ]

private theorem arrowVertexEdge_edge_eq {C : SSet.{v}}
    (a : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌) :
    SSet.yonedaEquiv.symm (arrowVertexEdge a).edge = arrowVertexEquiv C a := by
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      uncurry (SSet.yonedaEquiv.symm a))) = arrowVertexEquiv C a
  rw [Equiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 400000 in
/-- In any quasicategory with pullbacks, a monomorphism is right-cancellable in the homotopy
category. -/
theorem homMk_cancel_right_of_isMonomorphism {C : SSet.{v}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {z u v : C _⦋0⦌}
    (m : Edge u v) (hm : IsMonomorphism m)
    {f₁ f₂ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk u}
    (h : f₁ ≫ homMk m = f₂ ≫ homMk m) : f₁ = f₂ := by
  have hCart : IsCartesianEdge (arrowEndpoint C 1) (minSquare (SSet.yonedaEquiv.symm m.edge)) :=
    (isMonomorphism_iff_isCartesianEdge_minSquare hC m).1 hm
  have hPb : IsPullbackSquare (HigherToposTheory.MonomorphismCriteria.squareMin ≫
      SSet.yonedaEquiv.symm m.edge) := by
    have h1 := (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hCart
    rwa [minSquare, uncurry_curry] at h1
  have hId0 : SSet.yonedaEquiv.symm (Edge.id u).edge =
      lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        HigherToposTheory.MonomorphismCriteria.squareMin ≫ SSet.yonedaEquiv.symm m.edge := by
    rw [← Category.assoc]
    have hMin : lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        HigherToposTheory.MonomorphismCriteria.squareMin =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [hMin, Category.assoc]
    have hSrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm m.edge = SSet.const u := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact m.src_eq
    rw [hSrc, SSet.comp_const, ← yonedaEquiv_symm_edge_id']
  have hId1 : SSet.yonedaEquiv.symm (Edge.id u).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{v})) ≫
        HigherToposTheory.MonomorphismCriteria.squareMin ≫ SSet.yonedaEquiv.symm m.edge := by
    rw [← Category.assoc]
    have hMin : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{v})) ≫
        HigherToposTheory.MonomorphismCriteria.squareMin =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [hMin, Category.assoc]
    have hSrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm m.edge = SSet.const u := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact m.src_eq
    rw [hSrc, SSet.comp_const, ← yonedaEquiv_symm_edge_id']
  have hM0 : SSet.yonedaEquiv.symm m.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{v})) ≫
        HigherToposTheory.MonomorphismCriteria.squareMin ≫ SSet.yonedaEquiv.symm m.edge := by
    rw [← Category.assoc]
    have hMin : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{v})) ≫
        HigherToposTheory.MonomorphismCriteria.squareMin = 𝟙 (Δ[1] : SSet.{v}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [hMin, Category.id_comp]
  have hM1 : SSet.yonedaEquiv.symm m.edge =
      lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        HigherToposTheory.MonomorphismCriteria.squareMin ≫ SSet.yonedaEquiv.symm m.edge := by
    rw [← Category.assoc]
    have hMin : lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        HigherToposTheory.MonomorphismCriteria.squareMin = 𝟙 (Δ[1] : SSet.{v}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [hMin, Category.id_comp]
  obtain ⟨χ, hχ₁, hχ₂⟩ := hPb.exists_hom hId0 hId1 hM0 hM1 f₁ f₂ h
  rw [HomotopyCategory.homMk_id, Category.comp_id] at hχ₁ hχ₂
  exact hχ₁.symm.trans hχ₂

/-- Convert a vertex `s` of `spacesBaseSections w` into an edge `spacesPoint ⟶ w` in `spaces.{u}`. -/
private def spacesBaseSectionsToEdge (w : spaces.{u} _⦋0⦌) (s : (spacesBaseSections w) _⦋0⦌) :
    Edge spacesPoint.{u} w :=
  let cw : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const w
  let v := (pointSectionSpaceIso spacesProj.{u} cw).hom.app (op ⦋0⦌) s
  let a := (pullback.fst spacesProj.{u} cw ≫
    fixedSourceArrowsInclusion spacesPoint.{u}).app (op ⦋0⦌) v
  (arrowVertexEdge a).ofEq
    (by
      have hComp : (pullback.fst spacesProj.{u} cw ≫
          fixedSourceArrowsInclusion spacesPoint.{u}) ≫ arrowEndpoint spaces.{u} 0 =
          SSet.const spacesPoint.{u} := by
        rw [Category.assoc, fixedSourceArrowsInclusion_comp_arrowEndpoint, SSet.comp_const]
      have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hComp (op ⦋0⦌)) v
      exact h0.trans (constMap_app_vertex spacesPoint.{u} v))
    (by
      have hComp : (pullback.fst spacesProj.{u} cw ≫
          fixedSourceArrowsInclusion spacesPoint.{u}) ≫ arrowEndpoint spaces.{u} 1 =
          SSet.const w := by
        rw [Category.assoc]
        change pullback.fst spacesProj.{u} cw ≫ spacesProj.{u} = SSet.const w
        rw [pullback.condition, SSet.comp_const]
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hComp (op ⦋0⦌)) v
      exact h1.trans (constMap_app_vertex w v))

/-- For any edge `Φ : Δ[1] ⟶ fixedSourceArrows spacesPoint.{u}` projecting to `m : Edge w₁ w₂`,
the endpoint arrows `e₀ : spacesPoint ⟶ w₁` and `e₁ : spacesPoint ⟶ w₂` satisfy
`homMk e₀ ≫ homMk m = homMk e₁` in `ho(spaces.{u})`. -/
private theorem homMk_fixedSourceArrows_edge {w₁ w₂ : spaces.{u} _⦋0⦌}
    (Φ : (Δ[1] : SSet.{u + 1}) ⟶ fixedSourceArrows spacesPoint.{u})
    (m : Edge w₁ w₂) (hm : Φ ≫ spacesProj.{u} = SSet.yonedaEquiv.symm m.edge)
    (e₀ : Edge spacesPoint.{u} w₁) (e₁ : Edge spacesPoint.{u} w₂)
    (he₀ : e₀.edge = (arrowVertexEdge
      ((Φ ≫ fixedSourceArrowsInclusion spacesPoint.{u}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))).edge)
    (he₁ : e₁.edge = (arrowVertexEdge
      ((Φ ≫ fixedSourceArrowsInclusion spacesPoint.{u}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1))).edge) :
    homMk e₀ ≫ homMk m = homMk e₁ := by
  let s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u} :=
    uncurry (Φ ≫ fixedSourceArrowsInclusion spacesPoint.{u})
  have hLCE (i : Fin 2) : leftCylinderEndpoint i (Δ[1] : SSet.{u + 1}) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 1})) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  have hLeft : SSet.yonedaEquiv.symm (Edge.id spacesPoint.{u}).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ s := by
    have h0 := curry_arrowEndpoint (f := s) (0 : Fin 2)
    rw [curry_uncurry, hLCE 0] at h0
    rw [← h0, Category.assoc, fixedSourceArrowsInclusion_comp_arrowEndpoint,
      SSet.comp_const, ← yonedaEquiv_symm_edge_id']
  have hRight : SSet.yonedaEquiv.symm m.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ s := by
    have h1 := curry_arrowEndpoint (f := s) (1 : Fin 2)
    rw [curry_uncurry, hLCE 1] at h1
    rw [← h1]
    exact hm.symm
  have hTop : SSet.yonedaEquiv.symm e₀.edge =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s := by
    rw [he₀, arrowVertexEdge_edge_eq]
    have hD1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
        stdSimplex.δ (1 : Fin 2) := stdSimplex.δ_one_eq_const.symm
    have h := arrowVertexEquiv_δ_comp (Φ ≫ fixedSourceArrowsInclusion spacesPoint.{u}) (1 : Fin 2)
    rw [← hD1, SSet.const_comp, SSet.yonedaEquiv_const] at h
    exact h
  have hBot : SSet.yonedaEquiv.symm e₁.edge =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s := by
    rw [he₁, arrowVertexEdge_edge_eq]
    have hD0 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
        stdSimplex.δ (0 : Fin 2) := stdSimplex.δ_zero_eq_const.symm
    have h := arrowVertexEquiv_δ_comp (Φ ≫ fixedSourceArrowsInclusion spacesPoint.{u}) (0 : Fin 2)
    rw [← hD0, SSet.const_comp, SSet.yonedaEquiv_const] at h
    exact h
  have hSq := homMk_comp_eq_of_square hTop hLeft hRight hBot
  rw [HomotopyCategory.homMk_id, Category.id_comp] at hSq
  exact hSq

private theorem spacesBaseSectionsToEdge_homMk_eq_of_edge (w : spaces.{u} _⦋0⦌)
    {s₁ s₂ : (spacesBaseSections w) _⦋0⦌} (e : Edge s₁ s₂) :
    homMk (spacesBaseSectionsToEdge w s₁) = homMk (spacesBaseSectionsToEdge w s₂) := by
  let Φ : (Δ[1] : SSet.{u + 1}) ⟶ fixedSourceArrows spacesPoint.{u} :=
    SSet.yonedaEquiv.symm e.edge ≫
      (pointSectionSpaceIso spacesProj.{u} (SSet.const w)).hom ≫
      pullback.fst spacesProj.{u} (SSet.const w)
  have hΦ : Φ ≫ spacesProj.{u} = SSet.yonedaEquiv.symm (Edge.id w).edge := by
    dsimp only [Φ]
    rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
      SSet.comp_const, yonedaEquiv_symm_edge_id']
  have hEnd (j : Fin 2) (v : (spacesBaseSections w) _⦋0⦌)
      (hj : (spacesBaseSections w).δ (Fin.rev j) e.edge = v) :
      (Φ ≫ fixedSourceArrowsInclusion spacesPoint.{u}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm j) =
      (pullback.fst spacesProj.{u} (SSet.const w) ≫
        fixedSourceArrowsInclusion spacesPoint.{u}).app (op ⦋0⦌)
        ((pointSectionSpaceIso spacesProj.{u} (SSet.const w)).hom.app (op ⦋0⦌) v) := by
    have hC : SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm v := by
      have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
          stdSimplex.δ (Fin.rev j) := by
        fin_cases j
        · exact stdSimplex.δ_one_eq_const.symm
        · exact stdSimplex.δ_zero_eq_const.symm
      rw [hδ]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hj
    have hEval := congrArg (fun f ↦ SSet.yonedaEquiv (f ≫
      (pointSectionSpaceIso spacesProj.{u} (SSet.const w)).hom ≫
      pullback.fst spacesProj.{u} (SSet.const w) ≫
      fixedSourceArrowsInclusion spacesPoint.{u})) hC
    simpa only [Φ, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.comp_app,
      types_comp_apply] using hEval
  have hEq := homMk_fixedSourceArrows_edge Φ (Edge.id w) hΦ
    (spacesBaseSectionsToEdge w s₁) (spacesBaseSectionsToEdge w s₂)
    (by
      change (arrowVertexEdge _).edge = (arrowVertexEdge _).edge
      rw [← hEnd 0 s₁ e.src_eq])
    (by
      change (arrowVertexEdge _).edge = (arrowVertexEdge _).edge
      rw [← hEnd 1 s₂ e.tgt_eq])
  simpa only [HomotopyCategory.homMk_id, Category.comp_id] using hEq

/-- Well-defined map `π₀ (spacesBaseSections w) → (spacesPoint ⟶ w)` in `ho(spaces.{u})`. -/
private def spacesBaseSectionsToHom (w : spaces.{u} _⦋0⦌)
    (c : π₀ (spacesBaseSections w)) :
    HomotopyCategory.mk spacesPoint.{u} ⟶ HomotopyCategory.mk w :=
  homMk (spacesBaseSectionsToEdge w (π₀.mk_surjective c).choose)

private theorem spacesBaseSectionsToHom_mk (w : spaces.{u} _⦋0⦌)
    (s : (spacesBaseSections w) _⦋0⦌) :
    spacesBaseSectionsToHom w (π₀.mk s) = homMk (spacesBaseSectionsToEdge w s) := by
  dsimp only [spacesBaseSectionsToHom]
  have hRel := (π₀.mk_eq_mk_iff _ _).1 (π₀.mk_surjective (π₀.mk s)).choose_spec
  generalize (π₀.mk_surjective (π₀.mk s)).choose = s' at hRel
  induction hRel with
  | rel _ _ h => obtain ⟨e⟩ := h; exact spacesBaseSectionsToEdge_homMk_eq_of_edge w e
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem spacesBaseSectionsToHom_surjective (w : spaces.{u} _⦋0⦌) :
    Function.Surjective (spacesBaseSectionsToHom w) := by
  intro f
  obtain ⟨eRaw, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  let e : Edge spacesPoint.{u} w := eRaw
  let a : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) _⦋0⦌ :=
    (arrowVertexEquiv spaces.{u}).symm (SSet.yonedaEquiv.symm e.edge)
  have haEdge : (arrowVertexEdge a).edge = e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [arrowVertexEdge_edge_eq, Equiv.apply_symm_apply]
  have ha0 : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) a = spacesPoint.{u} := by
    have h1 := (arrowVertexEdge a).src_eq
    rw [haEdge] at h1
    exact h1.symm.trans e.src_eq
  have ha1 : (arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) a = w := by
    have h1 := (arrowVertexEdge a).tgt_eq
    rw [haEdge] at h1
    exact h1.symm.trans e.tgt_eq
  let pt : (Δ[0] : SSet.{u + 1}) ⟶ fixedSourceArrows spacesPoint.{u} :=
    pullback.lift (SSet.const a) (𝟙 (Δ[0] : SSet.{u + 1})) (by
      rw [SSet.const_comp, ha0, Category.id_comp])
  have hptFst : pt ≫ fixedSourceArrowsInclusion spacesPoint.{u} = SSet.const a :=
    pullback.lift_fst _ _ _
  have hpt : pt ≫ spacesProj.{u} = SSet.const w := by
    change (pt ≫ fixedSourceArrowsInclusion spacesPoint.{u}) ≫ arrowEndpoint spaces.{u} 1 =
      SSet.const w
    rw [hptFst, SSet.const_comp, ha1]
  let pbPt : (Δ[0] : SSet.{u + 1}) ⟶ pullback spacesProj.{u} (SSet.const w) :=
    pullback.lift pt (𝟙 (Δ[0] : SSet.{u + 1})) (by rw [hpt, Category.id_comp])
  let s : (spacesBaseSections w) _⦋0⦌ :=
    SSet.yonedaEquiv (pbPt ≫ (pointSectionSpaceIso spacesProj.{u} (SSet.const w)).inv)
  refine ⟨π₀.mk s, ?_⟩
  rw [spacesBaseSectionsToHom_mk]
  congr 1
  apply Edge.ext
  change (arrowVertexEdge _).edge = e.edge
  have hV : (pointSectionSpaceIso spacesProj.{u} (SSet.const w)).hom.app (op ⦋0⦌) s =
      SSet.yonedaEquiv pbPt := by
    dsimp only [s]
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hV]
  have hF : (pullback.fst spacesProj.{u} (SSet.const w) ≫
      fixedSourceArrowsInclusion spacesPoint.{u}).app (op ⦋0⦌) (SSet.yonedaEquiv pbPt) = a := by
    rw [← SSet.yonedaEquiv_comp, ← Category.assoc, pullback.lift_fst, hptFst, SSet.yonedaEquiv_const]
  rw [hF, haEdge]

/-- Evaluation at vertex `0` (`stdSimplex.δ 1`) of `pointSliceFiberOver W`. -/
private def pointSliceFiberOver_ev0 {x : spaces.{u} _⦋0⦌}
    (W : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌) :
    (pointSliceFiberOver W).left ⟶
      spacesBaseSections ((simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) W) :=
  sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (1 : Fin 2)) (by
    rw [(overVertexEdgeStruct x W).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])

private theorem weakEquivalence_pointSliceFiberOver_ev0 {x : spaces.{u} _⦋0⦌}
    (W : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌) :
    WeakEquivalence (pointSliceFiberOver_ev0 W) := by
  have hLA : IsLeftAnodyne (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) := by
    rw [stdSimplex.δ_one_eq_const]
    exact (isLeftAnodyne_iff_leftAnodyneExtensions _).2 (leftAnodyneExtensions_initialVertex_stdSimplex 1)
  exact weakEquivalence_sectionSpaceRestrictTo_leftAnodyne hLA spacesProj.{u}
    (leftFibrations_fixedSourceArrowsTarget _) _

/-- Canonical map from `π₀ (pointSliceFiber W b)` to global points `spacesPoint ⟶ π W`. -/
private def toGlobalPoint {x : spaces.{u} _⦋0⦌}
    (W : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x) :
    π₀ (pointSliceFiber W b) →
      (HomotopyCategory.mk spacesPoint.{u} ⟶
        HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) W)) :=
  spacesBaseSectionsToHom _ ∘ mapπ₀ (pullback.fst (pointSliceFiberOver W).hom b ≫
    pointSliceFiberOver_ev0 W)

private theorem toGlobalPoint_surjective {x : spaces.{u} _⦋0⦌}
    (W : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
    (t : HomotopyCategory.mk spacesPoint.{u} ⟶
      HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) W)) :
    ∃ (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x) (u : π₀ (pointSliceFiber W b)),
      toGlobalPoint W b u = t := by
  obtain ⟨c, hc⟩ := spacesBaseSectionsToHom_surjective _ t
  let : WeakEquivalence (pointSliceFiberOver_ev0 W) := weakEquivalence_pointSliceFiberOver_ev0 W
  obtain ⟨d, hd⟩ := (bijective_mapπ₀_of_weakEquivalence (pointSliceFiberOver_ev0 W)).2 c
  obtain ⟨w₀, rfl⟩ := π₀.mk_surjective d
  let b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x :=
    SSet.const ((pointSliceFiberOver W).hom.app (op ⦋0⦌) w₀)
  let u₀ : (pointSliceFiber W b) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const w₀) (𝟙 (Δ[0] : SSet.{u + 1})) (by
      rw [SSet.const_comp, Category.id_comp]))
  refine ⟨b, π₀.mk u₀, ?_⟩
  dsimp only [toGlobalPoint, Function.comp_apply]
  rw [mapπ₀_mk]
  have hFst : (pullback.fst (pointSliceFiberOver W).hom b ≫ pointSliceFiberOver_ev0 W).app
      (op ⦋0⦌) u₀ = (pointSliceFiberOver_ev0 W).app (op ⦋0⦌) w₀ := by
    dsimp only [u₀]
    rw [← SSet.yonedaEquiv_comp, ← Category.assoc, pullback.lift_fst, SSet.const_comp,
      SSet.yonedaEquiv_const]
  rw [hFst, ← mapπ₀_mk, hd, hc]

/-- Extracting the section `K ⟶ E` associated to a vertex `sSec : Δ[0] ⟶ sectionSpace p q`,
and evaluating it at any point `v : Δ[0] ⟶ K`. -/
private def sectionOfVertex {E S K : SSet.{v}} (p : E ⟶ S) (q : K ⟶ S)
    (sSec : (Δ[0] : SSet.{v}) ⟶ sectionSpace p q) : K ⟶ E :=
  lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
    (K ◁ (sSec ≫ pullback.fst ((ihom K).map p) (functionSpaceDiagramPoint q))) ≫
    (ihom.ev K).app E

private theorem sectionOfVertex_proj {E S K : SSet.{v}} (p : E ⟶ S) (q : K ⟶ S)
    (sSec : (Δ[0] : SSet.{v}) ⟶ sectionSpace p q) :
    sectionOfVertex p q sSec ≫ p = q := by
  have hCond := pullback.condition (f := (ihom K).map p) (g := functionSpaceDiagramPoint q)
  have h1 : (sSec ≫ pullback.fst ((ihom K).map p) (functionSpaceDiagramPoint q)) ≫ (ihom K).map p =
      curry (fst K (Δ[0] : SSet.{v}) ≫ q) := by
    rw [Category.assoc, hCond, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (sSec ≫ pullback.snd _ _) (𝟙 _), Category.id_comp]
    rfl
  dsimp only [sectionOfVertex]
  rw [Category.assoc, Category.assoc, ← ihom.ev_naturality, ← Category.assoc (K ◁ _),
    ← whiskerLeft_comp, h1]
  change lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (curry _) = q
  rw [uncurry_curry, lift_fst_assoc, Category.id_comp]

private theorem sectionOfVertex_eval {E S K : SSet.{v}} (p : E ⟶ S) (q : K ⟶ S)
    (sSec : (Δ[0] : SSet.{v}) ⟶ sectionSpace p q)
    (v : (Δ[0] : SSet.{v}) ⟶ K) {w : S _⦋0⦌} (hv : v ≫ q = SSet.const w) :
    (pointSectionSpaceIso p (SSet.const w)).hom.app (op ⦋0⦌)
      ((sectionSpaceRestrictTo p v hv).app (op ⦋0⦌) (SSet.yonedaEquiv sSec)) =
    SSet.yonedaEquiv (pullback.lift (v ≫ sectionOfVertex p q sSec) (𝟙 (Δ[0] : SSet.{v}))
      (by rw [Category.assoc, sectionOfVertex_proj, hv, Category.id_comp])) := by
  apply (SSet.yonedaEquiv.symm).injective
  rw [Equiv.symm_apply_apply]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      Equiv.symm_apply_apply, Category.assoc, pointSectionSpaceIso_hom_fst,
      ← Category.assoc (sSec ≫ _)]
    have hLift : (sSec ≫ sectionSpaceRestrictTo p v hv) ≫
        pullback.fst ((ihom (Δ[0] : SSet.{v})).map p) (functionSpaceDiagramPoint (SSet.const w)) =
        (sSec ≫ pullback.fst ((ihom K).map p) (functionSpaceDiagramPoint q)) ≫
          (MonoidalClosed.pre v).app E := by
      rw [Category.assoc, sectionSpaceRestrictTo, pullback.lift_fst, Category.assoc]
    rw [hLift, comp_pointCotensorNatIso_hom, uncurry_pre_app, ← Category.assoc]
    dsimp only [sectionOfVertex]
    have hV : lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{v})) (𝟙 (Δ[0] : SSet.{v})) ≫
        (v ▷ (Δ[0] : SSet.{v})) = v ≫ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hV, Category.assoc, uncurry_eq]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option maxHeartbeats 600000 in
private theorem toGlobalPoint_fiberπ₀Map {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂) (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x)
    (u : π₀ (pointSliceFiber W₁ b)) :
    toGlobalPoint W₂ b (fiberπ₀Map m b u) =
      toGlobalPoint W₁ b u ≫
        homMk (m.map (simplicialOvercategoryProjection (SSet.const x))) := by
  let : WeakEquivalence (kanFiberMap (edgeSectionSrcMap m) b) :=
    weakEquivalence_kanFiberMap_edgeSectionSrcMap m b
  obtain ⟨c, rfl⟩ := (bijective_mapπ₀_of_weakEquivalence
    (kanFiberMap (edgeSectionSrcMap m) b)).2 u
  rw [fiberπ₀Map_apply]
  obtain ⟨s, rfl⟩ := π₀.mk_surjective c
  let sSec : (Δ[0] : SSet.{u + 1}) ⟶ (edgeSectionOver m).left :=
    SSet.yonedaEquiv.symm s ≫ pullback.fst (edgeSectionOver m).hom b
  let Φ₂ : (Δ[2] : SSet.{u + 1}) ⟶ fixedSourceArrows spacesPoint.{u} :=
    sectionOfVertex spacesProj.{u} (edgeSimplexInSpaces m) sSec
  have hΦ₂_proj : Φ₂ ≫ spacesProj.{u} = edgeSimplexInSpaces m :=
    sectionOfVertex_proj spacesProj.{u} (edgeSimplexInSpaces m) sSec
  have hD2 : stdSimplex.δ (2 : Fin 3) ≫ edgeSimplexInSpaces m =
      SSet.yonedaEquiv.symm (m.map (simplicialOvercategoryProjection (SSet.const x))).edge := by
    dsimp only [edgeSimplexInSpaces]
    have hMap : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) =
        (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    have hInl : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u + 1}) Δ[0] := by
      rw [Iso.comp_inv_eq, ← hMap, simplicialJoinStdIso_inl]
    rw [← Category.assoc, hInl, ← simplicialOvercategoryProjection_homEquiv,
      SSet.yonedaEquiv_symm_comp]
    rfl
  let Φ : (Δ[1] : SSet.{u + 1}) ⟶ fixedSourceArrows spacesPoint.{u} :=
    stdSimplex.δ (2 : Fin 3) ≫ Φ₂
  have hΦ_proj : Φ ≫ spacesProj.{u} =
      SSet.yonedaEquiv.symm (m.map (simplicialOvercategoryProjection (SSet.const x))).edge := by
    dsimp only [Φ]; rw [Category.assoc, hΦ₂_proj, hD2]
  have h0_edge : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫
      edgeSimplexInSpaces m =
      SSet.const ((simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) W₁) := by
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [h0, Category.assoc, δ_one_edgeSimplexInSpaces,
      (overVertexEdgeStruct x W₁).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have h1_edge : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫
      edgeSimplexInSpaces m =
      SSet.const ((simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) W₂) := by
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [h1, Category.assoc, δ_zero_edgeSimplexInSpaces,
      (overVertexEdgeStruct x W₂).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hRes1 : sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (1 : Fin 3))
        (δ_one_edgeSimplexInSpaces m) ≫ pointSliceFiberOver_ev0 W₁ =
      sectionSpaceRestrictTo spacesProj.{u}
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3))) h0_edge := by
    dsimp only [pointSliceFiberOver_ev0]
    rw [sectionSpaceRestrictTo_comp_eq]
    congr 1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  have hRes2 : sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (0 : Fin 3))
        (δ_zero_edgeSimplexInSpaces m) ≫ pointSliceFiberOver_ev0 W₂ =
      sectionSpaceRestrictTo spacesProj.{u}
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) h1_edge := by
    dsimp only [pointSliceFiberOver_ev0]
    rw [sectionSpaceRestrictTo_comp_eq]
    congr 1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  have hEnd0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      stdSimplex.δ (2 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  have hEnd1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      stdSimplex.δ (2 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  dsimp only [toGlobalPoint, Function.comp_apply]
  rw [mapπ₀_mk, mapπ₀_mk, mapπ₀_mk, mapπ₀_mk, spacesBaseSectionsToHom_mk, spacesBaseSectionsToHom_mk]
  symm
  have hsSec : (pullback.fst (edgeSectionOver m).hom b).app (op ⦋0⦌) s = SSet.yonedaEquiv sSec := by
    dsimp only [sSec]; rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  refine homMk_fixedSourceArrows_edge Φ (m.map (simplicialOvercategoryProjection (SSet.const x)))
    hΦ_proj _ _ ?_ ?_
  · change (arrowVertexEdge _).edge = (arrowVertexEdge _).edge
    apply congrArg (fun a ↦ (arrowVertexEdge a).edge)
    have hV1 : (pullback.fst (pointSliceFiberOver W₁).hom b ≫ pointSliceFiberOver_ev0 W₁).app
        (op ⦋0⦌) ((kanFiberMap (edgeSectionSrcMap m) b).app (op ⦋0⦌) s) =
      (sectionSpaceRestrictTo spacesProj.{u} (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3))) h0_edge).app
        (op ⦋0⦌) (SSet.yonedaEquiv sSec) := by
      have hF : kanFiberMap (edgeSectionSrcMap m) b ≫ pullback.fst (pointSliceFiberOver W₁).hom b ≫
          pointSliceFiberOver_ev0 W₁ =
          pullback.fst (edgeSectionOver m).hom b ≫
            (edgeSectionSrcMap m).left ≫ pointSliceFiberOver_ev0 W₁ := by
        rw [← Category.assoc, kanFiberMap_fst, Category.assoc]
      change (kanFiberMap (edgeSectionSrcMap m) b ≫ pullback.fst _ b ≫ pointSliceFiberOver_ev0 W₁).app
        (op ⦋0⦌) s = _
      rw [hF, NatTrans.comp_app, types_comp_apply, hsSec]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hRes1 (op ⦋0⦌)) _
    rw [hV1, sectionOfVertex_eval, ← SSet.yonedaEquiv_comp, ← Category.assoc, pullback.lift_fst]
    dsimp only [Φ]
    rw [← hEnd0, Category.assoc, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const,
      Category.assoc]
  · change (arrowVertexEdge _).edge = (arrowVertexEdge _).edge
    apply congrArg (fun a ↦ (arrowVertexEdge a).edge)
    have hV2 : (pullback.fst (pointSliceFiberOver W₂).hom b ≫ pointSliceFiberOver_ev0 W₂).app
        (op ⦋0⦌) ((kanFiberMap (edgeSectionTgtMap m) b).app (op ⦋0⦌) s) =
      (sectionSpaceRestrictTo spacesProj.{u} (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) h1_edge).app
        (op ⦋0⦌) (SSet.yonedaEquiv sSec) := by
      have hF : kanFiberMap (edgeSectionTgtMap m) b ≫ pullback.fst (pointSliceFiberOver W₂).hom b ≫
          pointSliceFiberOver_ev0 W₂ =
          pullback.fst (edgeSectionOver m).hom b ≫
            (edgeSectionTgtMap m).left ≫ pointSliceFiberOver_ev0 W₂ := by
        rw [← Category.assoc, kanFiberMap_fst, Category.assoc]
      change (kanFiberMap (edgeSectionTgtMap m) b ≫ pullback.fst _ b ≫ pointSliceFiberOver_ev0 W₂).app
        (op ⦋0⦌) s = _
      rw [hF, NatTrans.comp_app, types_comp_apply, hsSec]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hRes2 (op ⦋0⦌)) _
    rw [hV2, sectionOfVertex_eval, ← SSet.yonedaEquiv_comp, ← Category.assoc, pullback.lift_fst]
    dsimp only [Φ]
    rw [← hEnd1, Category.assoc, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const,
      Category.assoc]

set_option maxHeartbeats 600000 in
/-- **Fibrewise exactness criterion in `pointSlice spaces.{u} x`**:
any composite-vanishing pointed pair `A --α--> B --β--> C` in `pointSlice spaces.{u} x`
with `0`-truncated target `C.obj` is exact (`IsExactPointedPair α β`) whenever it is
exact on `π₀` of every homotopy fibre `pointSliceFiber _ b`. -/
theorem isExactPointedPair_pointSlice_spaces_of_fiberwise {x : spaces.{u} _⦋0⦌}
    {A B C : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      (overcategoryVertex (Edge.id x))}
    (α : PointedMorphism A B) (β : PointedMorphism B C)
    (hC : letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
            quasicategory_simplicialOvercategory _
          IsTruncatedObject 0 C.obj)
    (hComp : letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
               quasicategory_simplicialOvercategory _
             homMk α.edge ≫ homMk β.edge =
               ((SimplicialMap.isHFinal_iff_isFinal _).2
                 (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some.from _ ≫
               homMk C.point)
    (hFib : ∀ (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x)
        (pt₀ : π₀ (pointSliceFiber (overcategoryVertex (Edge.id x)) b))
        (y : π₀ (pointSliceFiber B.obj b)),
        fiberπ₀Map β.edge b y = fiberπ₀Map C.point b pt₀ →
        ∃ a : π₀ (pointSliceFiber A.obj b), fiberπ₀Map α.edge b a = y) :
    IsExactPointedPair α β := by
  let π := simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  have hPbSp : IsCartesianFibration (arrowEndpoint spaces.{u} 1) :=
    spaces_arrowTarget_isCartesianFibration
  have hColimSp : ∀ p : (simplexCategoryNerve.{u + 1}).op ⟶ spaces.{u}, ∃ c, IsInfinityColimit p c :=
    fun p ↦ spaces_exists_infinityColimit p
  -- Step 1: Obtain a kernel pullback square `K` of `β` in `pointSlice spaces.{u} x`.
  obtain ⟨K'⟩ := exists_kernelSquare hPbSp (β.map π)
  obtain ⟨K, _, _, _⟩ := exists_kernelSquare_lift_of_isRightFibration hπ β K'
  -- Step 2: Factor `α` through `K.inclusion` using `hComp`.
  have hPbK : IsPullbackSquare (uncurry K.square) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare K.square).1 K.isCartesian
  have hLCE (i : Fin 2) : leftCylinderEndpoint i (Δ[1] : SSet.{u + 1}) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 1})) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  have hTop : SSet.yonedaEquiv.symm K.toTerminal.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ uncurry K.square := by
    have h := curry_arrowEndpoint (f := uncurry K.square) (0 : Fin 2)
    rw [curry_uncurry, hLCE 0] at h; rw [← h, K.top_eq]
  have hBot : SSet.yonedaEquiv.symm β.edge.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ uncurry K.square := by
    have h := curry_arrowEndpoint (f := uncurry K.square) (1 : Fin 2)
    rw [curry_uncurry, hLCE 1] at h; rw [← h, K.bottom_eq]
  have hLeft : SSet.yonedaEquiv.symm K.inclusion.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ uncurry K.square := by
    have h := arrowVertexEquiv_δ_comp K.square (1 : Fin 2)
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const] at h
    rw [← K.left_eq, stdSimplex.δ_one_eq_const]
    exact h
  have hRight : SSet.yonedaEquiv.symm C.point.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ uncurry K.square := by
    have h := arrowVertexEquiv_δ_comp K.square (0 : Fin 2)
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const] at h
    rw [← K.right_eq, stdSimplex.δ_zero_eq_const]
    exact h
  obtain ⟨αBarHom, hαBar_incl, _⟩ := hPbK.exists_hom hLeft hTop hBot hRight
    (homMk α.edge)
    (((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some.from _)
    hComp
  obtain ⟨αBarRaw, hαBar⟩ := exists_edge_of_homotopyCategory_hom αBarHom
  let αBar : Edge A.obj K.obj := αBarRaw
  have hFac : homMk αBar ≫ homMk K.inclusion = homMk α.edge := by
    change homMk αBarRaw ≫ homMk K.inclusion = homMk α.edge
    rw [hαBar]; exact hαBar_incl
  -- Step 3: `K.inclusion.map π` is a monomorphism in `spaces.{u}`.
  have htNeg2 : IsTruncatedObject (-2) (overcategoryVertex (Edge.id x)) :=
    (isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_overcategoryVertex_id x)
  have hMonoPt : IsMonomorphism C.point :=
    isMonomorphism_of_isTruncatedObject_neg_two_zero htNeg2 hC C.point
  have hMonoIncl : IsMonomorphism K.inclusion := by
    have hLim := (isCartesianEdge_arrowTarget_iff_isLimitDiagram K.square).1 K.isCartesian
    have hR_v : K.square.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ K.square) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    have hL_v : K.square.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ K.square) := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    have h := hLim.isTruncatedMorphism_of_pullback (isTruncatedMorphism_of_same_edge (by
      apply SSet.yonedaEquiv.symm.injective
      rw [arrowVertexEdge_edge_eq, hR_v, K.right_eq]) hMonoPt)
    exact isTruncatedMorphism_of_same_edge (by
      apply SSet.yonedaEquiv.symm.injective
      rw [arrowVertexEdge_edge_eq, hL_v, K.left_eq]) h
  have hMonoInclSp : IsMonomorphism (K.inclusion.map π) :=
    (hπ.isTruncatedMorphism_map_iff (-1) K.inclusion).1 hMonoIncl
  -- Step 4: `αBar.map π` is `PointSurjective` in `spaces.{u}`.
  have hFacProj : homMk (αBar.map π) ≫ homMk (K.inclusion.map π) = homMk (α.edge.map π) := by
    obtain ⟨σF⟩ := compStruct_of_homMk_comp_eq hFac
    exact HomotopyCategory.homMk_comp_homMk (σF.map π)
  have hSurj : PointSurjective (αBar.map π) := by
    intro t
    obtain ⟨b, k, hk⟩ := toGlobalPoint_surjective K.obj t
    let y := fiberπ₀Map K.inclusion b k
    have hCommK : homMk K.inclusion ≫ homMk β.edge = homMk K.toTerminal ≫ homMk C.point := K.comm
    obtain ⟨cMidRaw, hcMid⟩ := exists_edge_of_homotopyCategory_hom (homMk K.inclusion ≫ homMk β.edge)
    let cMid : Edge K.obj C.obj := cMidRaw
    obtain ⟨σ₁⟩ := compStruct_of_homMk_comp_eq (hcMid.symm : homMk K.inclusion ≫ homMk β.edge = homMk cMid)
    obtain ⟨σ₂⟩ := compStruct_of_homMk_comp_eq ((hCommK.symm.trans hcMid.symm) :
      homMk K.toTerminal ≫ homMk C.point = homMk cMid)
    have hβy : fiberπ₀Map β.edge b y = fiberπ₀Map C.point b (fiberπ₀Map K.toTerminal b k) := by
      change (fiberπ₀Map β.edge b ∘ fiberπ₀Map K.inclusion b) k =
        (fiberπ₀Map C.point b ∘ fiberπ₀Map K.toTerminal b) k
      rw [← fiberπ₀Map_comp σ₁ b, ← fiberπ₀Map_comp σ₂ b]
    obtain ⟨a, ha⟩ := hFib b (fiberπ₀Map K.toTerminal b k) y hβy
    refine ⟨toGlobalPoint A.obj b a, ?_⟩
    apply homMk_cancel_right_of_isMonomorphism hPbSp (K.inclusion.map π) hMonoInclSp
    rw [Category.assoc, hFacProj, ← toGlobalPoint_fiberπ₀Map α.edge b a, ha,
      toGlobalPoint_fiberπ₀Map K.inclusion b k, hk]
  -- Step 5: `PointSurjective` ⇒ `IsEffectiveEpimorphism` in `spaces.{u}` ⇒ `IsEffectiveEpimorphism` in `pointSlice`.
  have hEpiSp : IsEffectiveEpimorphism (αBar.map π) :=
    isEffectiveEpimorphism_spaces_of_pointSurjective (αBar.map π) hSurj
  have hEpi : IsEffectiveEpimorphism αBar :=
    (isEffectiveEpimorphism_iff_map_sliceProjection (pointClass x) hColimSp αBar).2 hEpiSp
  exact ⟨K, αBar, hFac, hEpi⟩

end FiberwiseExactness

/-! ### Section 2: Exactness of `RelativeHomotopySeq (spacesEdgeOfHom p)` for a Kan fibration -/

private theorem fiberπ₀Map_comp₃ {x : (spaces.{u}) _⦋0⦌}
    {a b c d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (e₁ : Edge a b) (e₂ : Edge b c) (e₃ : Edge c d) (m : Edge a d)
    (hm : letI : (simplicialOvercategory (SSet.const x :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk e₁ ≫ homMk e₂ ≫ homMk e₃ = homMk m)
    (pt : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x)
    (u : π₀ (pointSliceFiber a pt)) :
    fiberπ₀Map m pt u = fiberπ₀Map e₃ pt (fiberπ₀Map e₂ pt (fiberπ₀Map e₁ pt u)) := by
  let : (simplicialOvercategory (SSet.const x :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨e₂₃, he₂₃⟩ := exists_edge_homMk_eq (homMk e₂ ≫ homMk e₃)
  obtain ⟨σ₂₃⟩ := compStruct_of_homMk_comp_eq he₂₃.symm
  obtain ⟨σ₁⟩ := compStruct_of_homMk_comp_eq ((congrArg (homMk e₁ ≫ ·) he₂₃).trans hm)
  rw [fiberπ₀Map_comp σ₁ pt, Function.comp_apply, fiberπ₀Map_comp σ₂₃ pt, Function.comp_apply]

private theorem fiberπ₀Map_comp₄ {x : (spaces.{u}) _⦋0⦌}
    {a b c d e : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (e₁ : Edge a b) (e₂ : Edge b c) (e₃ : Edge c d) (e₄ : Edge d e) (m : Edge a e)
    (hm : letI : (simplicialOvercategory (SSet.const x :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk e₁ ≫ homMk e₂ ≫ homMk e₃ ≫ homMk e₄ = homMk m)
    (pt : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x)
    (u : π₀ (pointSliceFiber a pt)) :
    fiberπ₀Map m pt u =
      fiberπ₀Map e₄ pt (fiberπ₀Map e₃ pt (fiberπ₀Map e₂ pt (fiberπ₀Map e₁ pt u))) := by
  let : (simplicialOvercategory (SSet.const x :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨e₂₃, he₂₃⟩ := exists_edge_homMk_eq (homMk e₂ ≫ homMk e₃)
  obtain ⟨σ₂₃⟩ := compStruct_of_homMk_comp_eq he₂₃.symm
  have hm' : homMk e₁ ≫ homMk e₂₃ ≫ homMk e₄ = homMk m := by
    rw [he₂₃, Category.assoc]; exact hm
  rw [fiberπ₀Map_comp₃ e₁ e₂₃ e₄ m hm' pt u, fiberπ₀Map_comp σ₂₃ pt, Function.comp_apply]

private theorem rawI_eq {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}
    (B : ArrowConeBundle f) (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    B.rawI n = (B.fibJoinToArrowIso n).hom ≫ (B.fibArrowToHemiTgtIso n).hom ≫
      (B.hemiTgt n).res (B.dom n) (domToHemiTgt n)
        (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
        (hemiTgtBase n) (hemiTgtBase_proj n) (domBase n) (domBase_proj n) (domToHemiTgt_base n) :=
  rfl

private theorem rawδ_comp_eq {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}
    (B : ArrowConeBundle f) (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (B.hemiSrcToPullIso n).hom ≫ B.rawδ n ≫ (B.fibJoinToArrowIso n).hom ≫
      (B.fibArrowToHemiTgtIso n).hom =
    (B.hemiSrc n).res (B.hemiTgt n) (hemiTgtToHemiSrc n)
      (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
      (hemiSrcBase n) (hemiSrcBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
      (hemiTgtToHemiSrc_base n) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  dsimp only [ArrowConeBundle.rawδ]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

section KanFibrationExactness

variable {X Y : KanCat.{u}} (p : X ⟶ Y) [Fibration p.hom]

private abbrev liftedY (Y : KanCat.{u}) : SSet.{u + 1} :=
  (SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (spaces.ofKan Y)).obj

private local instance kanComplex_liftedY (Y : KanCat.{u}) : (liftedY Y).KanComplex := by
  let : (spaces.vertexEquiv (spaces.ofKan Y)).obj.KanComplex :=
    (spaces.vertexEquiv (spaces.ofKan Y)).property
  exact (kanComplex_ulift_iff _).2 inferInstance

private local instance fibration_liftedSpacesHom_inst : Fibration (liftedSpacesHom p) :=
  fibration_liftedSpacesHom p

private local instance fibration_terminalBase_liftedY (Y : KanCat.{u}) :
    Fibration (terminalBase (liftedY Y)) :=
  fibration_from_terminal

private theorem kanFiberMap_comp_apply {B : SSet.{v}} {U V W : Over B}
    (f : U ⟶ V) (g : V ⟶ W) (a : (Δ[0] : SSet.{v}) ⟶ B) (x : π₀ (kanFiber U a)) :
    mapπ₀ (kanFiberMap (f ≫ g) a) x =
      mapπ₀ (kanFiberMap g a) (mapπ₀ (kanFiberMap f a) x) := by
  have hComp : kanFiberMap (f ≫ g) a = kanFiberMap f a ≫ kanFiberMap g a :=
    congrArg Over.Hom.left ((Over.pullback a).map_comp f g)
  rw [hComp, SSet.mapπ₀_comp_apply]

private theorem kanFiberMap_id_apply {B : SSet.{v}} (U : Over B)
    (a : (Δ[0] : SSet.{v}) ⟶ B) (x : π₀ (kanFiber U a)) :
    mapπ₀ (kanFiberMap (𝟙 U) a) x = x := by
  have hId : kanFiberMap (𝟙 U) a = 𝟙 (kanFiber U a) :=
    congrArg Over.Hom.left ((Over.pullback a).map_id U)
  rw [hId, SSet.mapπ₀_id_apply]

private def strictOverIsoπ₀Equiv {B : SSet.{v}} {U V : Over B} (e : U ≅ V)
    (a : (Δ[0] : SSet.{v}) ⟶ B) :
    π₀ (kanFiber U a) ≃ π₀ (kanFiber V a) where
  toFun := mapπ₀ (kanFiberMap e.hom a)
  invFun := mapπ₀ (kanFiberMap e.inv a)
  left_inv x := by rw [← kanFiberMap_comp_apply, e.hom_inv_id, kanFiberMap_id_apply]
  right_inv x := by rw [← kanFiberMap_comp_apply, e.inv_hom_id, kanFiberMap_id_apply]

/-- Lightweight `Over` isomorphism between `strictArrowOver` objects with equal basepoints
(defined by `subst`, avoiding kernel unfolding of `strictArrowOver`). -/
private def strictArrowOverPointIso {X' Y' A B : SSet.{v}} (p' : X' ⟶ Y') (i : A ⟶ B)
    {a₁ a₂ : (Δ[0] : SSet.{v}) ⟶ A} (ha : a₁ = a₂) :
    strictArrowOver p' i a₁ ≅ strictArrowOver p' i a₂ := by
  subst ha; exact Iso.refl _

private theorem strictArrowPoint_pointIso {X' Y' A B : SSet.{v}} (p' : X' ⟶ Y') (i : A ⟶ B)
    {a₁ a₂ : (Δ[0] : SSet.{v}) ⟶ A} (ha : a₁ = a₂) :
    strictArrowPoint p' i a₁ ≫ (strictArrowOverPointIso p' i ha).hom =
      strictArrowPoint p' i a₂ := by
  subst ha; exact Category.comp_id _

private theorem strictArrowOverMap_pointIso {X' Y' A' B' A B : SSet.{v}} (p' : X' ⟶ Y')
    {i' : A' ⟶ B'} {i : A ⟶ B} (u : A' ⟶ A) (v : B' ⟶ B) (w : u ≫ i = i' ≫ v)
    {a₁ a₂ : (Δ[0] : SSet.{v}) ⟶ A} (ha : a₁ = a₂)
    {b₁ b₂ : (Δ[0] : SSet.{v}) ⟶ A'} (hb : b₁ = b₂)
    (h₁ : b₁ ≫ u = a₁) (h₂ : b₂ ≫ u = a₂) :
    (strictArrowOverPointIso p' i ha).inv ≫ strictArrowOverMap p' u v w h₁ ≫
      (strictArrowOverPointIso p' i' hb).hom =
    strictArrowOverMap p' u v w h₂ := by
  subst ha; subst hb
  simp only [strictArrowOverPointIso, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]

private theorem const_zero_eq_id_point :
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) =
      𝟙 (Δ[0] : SSet.{v}) :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- `pullStrictIso` with basepoint `SSet.const (stdSimplex.obj₀Equiv.symm 0)` instead of `𝟙 Δ[0]`. -/
private def pullStrictIsoConst (n : ℕ) :
    strictArrowOver (liftedSpacesHom p)
      (SSet.const (boundaryLastVertex.{u + 1} n) : (Δ[0] : SSet.{u + 1}) ⟶ Equator n)
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≅
      strictPulledBackEquatorOver (liftedSpacesHom p) (terminalBase (liftedY Y)) n :=
  strictArrowOverPointIso (liftedSpacesHom p) (SSet.const (boundaryLastVertex n))
    const_zero_eq_id_point ≪≫ pullStrictIso (liftedSpacesHom p) n

private theorem fibration_strictArrowOver_pullConst (n : ℕ) :
    Fibration (strictArrowOver (liftedSpacesHom p)
      (SSet.const (boundaryLastVertex.{u + 1} n) : (Δ[0] : SSet.{u + 1}) ⟶ Equator n)
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))).hom := by
  rw [const_zero_eq_id_point]
  exact fibration_strictArrowOver_pull (liftedSpacesHom p) n

/-- Fibrewise `π₀` equivalence identifying `S.domObj n` with `strictEquatorOver (p' ≫ q') n`. -/
private def domStrictEquiv (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X)) :
    π₀ (pointSliceFiber (S.domObj n).obj b) ≃
      π₀ (kanFiber (strictEquatorOver (liftedSpacesHom p ≫ terminalBase (liftedY Y)) n)
        (b ≫ baseSectionsToLiftedXMap p E)) := by
  let : Fibration (strictArrowOver (liftedSpacesHom p) (𝟙 (Equator n))
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_dom _ n
  exact (Equiv.ofBijective _ (fiberπ₀Map_bijective_of_isLocalizationMorphism_zero
      (S.domTrunc n).truncEdge (S.domTrunc n).isLoc b)).symm.trans <|
    (coneFiberπ₀Equiv p E (𝟙 (Equator n)) (boundaryLastVertex n) (S.cones.dom n) b).trans
    (strictOverIsoπ₀Equiv (domStrictIso (liftedSpacesHom p) n) (b ≫ baseSectionsToLiftedXMap p E))

/-- Fibrewise `π₀` equivalence identifying `S.pullObj n` with `strictPulledBackEquatorOver p' q' n`. -/
private def pullStrictEquiv (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X)) :
    π₀ (pointSliceFiber (S.pullObj n).obj b) ≃
      π₀ (kanFiber (strictPulledBackEquatorOver (liftedSpacesHom p) (terminalBase (liftedY Y)) n)
        (b ≫ baseSectionsToLiftedXMap p E)) := by
  let : Fibration (strictArrowOver (liftedSpacesHom p)
      (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u + 1}) ⟶ Equator n)
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))).hom :=
    fibration_strictArrowOver_pullConst p n
  exact (Equiv.ofBijective _ (fiberπ₀Map_bijective_of_isLocalizationMorphism_zero
      (S.pullTrunc n).truncEdge (S.pullTrunc n).isLoc b)).symm.trans <|
    (coneFiberπ₀Equiv p E (SSet.const (boundaryLastVertex n)) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
      (S.cones.pull n) b).trans
    (strictOverIsoπ₀Equiv (pullStrictIsoConst p n) (b ≫ baseSectionsToLiftedXMap p E))

private def fibJoinToArrowEdge (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ) :
    Edge (S.cones.fibJoinVertex n) (S.cones.fibArrowVertex n) :=
  letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  (exists_edge_homMk_eq (S.cones.fibJoinToArrowIso n).hom).choose

omit [Fibration p.hom] in
private theorem homMk_fibJoinToArrowEdge (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
    homMk (fibJoinToArrowEdge p S n) = (S.cones.fibJoinToArrowIso n).hom :=
  letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  (exists_edge_homMk_eq (S.cones.fibJoinToArrowIso n).hom).choose_spec

/-- Fibrewise `π₀` equivalence identifying `S.relObj n` with `strictEquatorOver p' n`. -/
private def relStrictEquiv (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X)) :
    π₀ (pointSliceFiber (S.relObj n).obj b) ≃
      π₀ (kanFiber (strictEquatorOver (liftedSpacesHom p) n)
        (b ≫ baseSectionsToLiftedXMap p E)) := by
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  let : Fibration (strictArrowOver (liftedSpacesHom p)
      (stdSimplex.isTerminalObj₀.from (Equator n))
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_fibArrow _ n
  have hBijJA : Function.Bijective (fiberπ₀Map (fibJoinToArrowEdge p S n) b) :=
    fiberπ₀Map_bijective_of_isIso (fibJoinToArrowEdge p S n)
      (by rw [homMk_fibJoinToArrowEdge]; infer_instance) b
  exact (Equiv.ofBijective _ (fiberπ₀Map_bijective_of_isLocalizationMorphism_zero
      (S.relTrunc n).truncEdge (S.relTrunc n).isLoc b)).symm.trans <|
    (Equiv.ofBijective _ hBijJA).trans <|
    (coneFiberπ₀Equiv p E (stdSimplex.isTerminalObj₀.from (Equator n)) (boundaryLastVertex n)
      (S.cones.fibArrow n) b).trans
    (strictOverIsoπ₀Equiv (fibArrowStrictIso (liftedSpacesHom p) n) (b ≫ baseSectionsToLiftedXMap p E))

private theorem domStrictEquiv_trunc (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (u₀ : π₀ (pointSliceFiber (S.cones.domVertex n) b)) :
    letI : Fibration (strictArrowOver (liftedSpacesHom p) (𝟙 (Equator n))
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_dom _ n
    domStrictEquiv p E S n b (fiberπ₀Map (S.domTrunc n).truncEdge b u₀) =
      mapπ₀ (kanFiberMap (domStrictIso (liftedSpacesHom p) n).hom
        (b ≫ baseSectionsToLiftedXMap p E))
        (coneFiberπ₀Equiv p E (𝟙 (Equator n)) (boundaryLastVertex n) (S.cones.dom n) b u₀) := by
  dsimp only [domStrictEquiv, Equiv.trans_apply, strictOverIsoπ₀Equiv, Equiv.coe_fn_mk]
  rw [Equiv.ofBijective_symm_apply_apply]

private theorem pullStrictEquiv_trunc (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (u₀ : π₀ (pointSliceFiber (S.cones.pullVertex n) b)) :
    letI : Fibration (strictArrowOver (liftedSpacesHom p)
      (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u + 1}) ⟶ Equator n)
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))).hom :=
      fibration_strictArrowOver_pullConst p n
    pullStrictEquiv p E S n b (fiberπ₀Map (S.pullTrunc n).truncEdge b u₀) =
      mapπ₀ (kanFiberMap (pullStrictIsoConst p n).hom
        (b ≫ baseSectionsToLiftedXMap p E))
        (coneFiberπ₀Equiv p E (SSet.const (boundaryLastVertex n)) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
          (S.cones.pull n) b u₀) := by
  dsimp only [pullStrictEquiv, Equiv.trans_apply, strictOverIsoπ₀Equiv, Equiv.coe_fn_mk]
  rw [Equiv.ofBijective_symm_apply_apply]

private theorem relStrictEquiv_trunc (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (u₀ : π₀ (pointSliceFiber (S.cones.fibJoinVertex n) b)) :
    letI : Fibration (strictArrowOver (liftedSpacesHom p)
      (stdSimplex.isTerminalObj₀.from (Equator n))
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_fibArrow _ n
    relStrictEquiv p E S n b (fiberπ₀Map (S.relTrunc n).truncEdge b u₀) =
      mapπ₀ (kanFiberMap (fibArrowStrictIso (liftedSpacesHom p) n).hom
        (b ≫ baseSectionsToLiftedXMap p E))
        (coneFiberπ₀Equiv p E (stdSimplex.isTerminalObj₀.from (Equator n)) (boundaryLastVertex n)
          (S.cones.fibArrow n) b (fiberπ₀Map (fibJoinToArrowEdge p S n) b u₀)) := by
  dsimp only [relStrictEquiv, Equiv.trans_apply, strictOverIsoπ₀Equiv, Equiv.coe_fn_mk]
  rw [Equiv.ofBijective_symm_apply_apply]
  rfl

private theorem domStrictEquiv_basePoint (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (pt₀ : π₀ (pointSliceFiber (overcategoryVertex (Edge.id (spaces.ofKan X))) b)) :
    domStrictEquiv p E S n b (fiberπ₀Map (S.domObj n).point b pt₀) =
      π₀.mk (kanFiberBasepoint (strictEquatorPoint (liftedSpacesHom p ≫ terminalBase (liftedY Y)) n)
        (b ≫ baseSectionsToLiftedXMap p E)) := by
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  let : Fibration (strictArrowOver (liftedSpacesHom p) (𝟙 (Equator n))
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_dom _ n
  obtain ⟨σ⟩ := compStruct_of_homMk_comp_eq (S.domTrunc n).comm
  have hStep : fiberπ₀Map (S.domObj n).point b pt₀ =
      fiberπ₀Map (S.domTrunc n).truncEdge b
        (fiberπ₀Map ((S.cones.dom n).basePointEdge (domBase n) (domBase_proj n)) b pt₀) := by
    change _ = (fiberπ₀Map (S.domTrunc n).truncEdge b ∘ _) pt₀
    rw [← fiberπ₀Map_comp σ b]
  rw [hStep]
  dsimp only [domStrictEquiv, Equiv.trans_apply, strictOverIsoπ₀Equiv, Equiv.coe_fn_mk]
  rw [Equiv.ofBijective_symm_apply_apply]
  change mapπ₀ (kanFiberMap (domStrictIso (liftedSpacesHom p) n).hom _)
    (coneFiberπ₀Equiv p E (𝟙 (Equator n)) (boundaryLastVertex n) (S.cones.dom n) b
      (fiberπ₀Map ((S.cones.dom n).basePointEdge _ _) b pt₀)) = _
  rw [coneFiberπ₀Equiv_basePoint]
  exact mapπ₀_kanFiberMap_basepoint _ _ _ (domStrictIso_point (liftedSpacesHom p) n) _

private theorem pullStrictEquiv_basePoint (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (pt₀ : π₀ (pointSliceFiber (overcategoryVertex (Edge.id (spaces.ofKan X))) b)) :
    pullStrictEquiv p E S n b (fiberπ₀Map (S.pullObj n).point b pt₀) =
      π₀.mk (kanFiberBasepoint (strictPulledBackEquatorPoint (liftedSpacesHom p) (terminalBase (liftedY Y)) n)
        (b ≫ baseSectionsToLiftedXMap p E)) := by
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  let : Fibration (strictArrowOver (liftedSpacesHom p)
      (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u + 1}) ⟶ Equator n)
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))).hom :=
    fibration_strictArrowOver_pullConst p n
  obtain ⟨σ⟩ := compStruct_of_homMk_comp_eq (S.pullTrunc n).comm
  have hStep : fiberπ₀Map (S.pullObj n).point b pt₀ =
      fiberπ₀Map (S.pullTrunc n).truncEdge b
        (fiberπ₀Map ((S.cones.pull n).basePointEdge (pullBase n) (pullBase_proj n)) b pt₀) := by
    change _ = (fiberπ₀Map (S.pullTrunc n).truncEdge b ∘ _) pt₀
    rw [← fiberπ₀Map_comp σ b]
  rw [hStep]
  dsimp only [pullStrictEquiv, Equiv.trans_apply, strictOverIsoπ₀Equiv, Equiv.coe_fn_mk]
  rw [Equiv.ofBijective_symm_apply_apply]
  change mapπ₀ (kanFiberMap (pullStrictIsoConst p n).hom _)
    (coneFiberπ₀Equiv p E (SSet.const (boundaryLastVertex n)) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
      (S.cones.pull n) b (fiberπ₀Map ((S.cones.pull n).basePointEdge _ _) b pt₀)) = _
  rw [coneFiberπ₀Equiv_basePoint]
  have hPt : strictArrowPoint (liftedSpacesHom p) (SSet.const (boundaryLastVertex n))
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫ (pullStrictIsoConst p n).hom =
      strictPulledBackEquatorPoint (liftedSpacesHom p) (terminalBase (liftedY Y)) n := by
    dsimp only [pullStrictIsoConst, Iso.trans_hom]
    rw [← Category.assoc, strictArrowPoint_pointIso]
    exact pullStrictIso_point (liftedSpacesHom p) n
  exact mapπ₀_kanFiberMap_basepoint _ _ _ hPt _

private theorem relStrictEquiv_basePoint (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (pt₀ : π₀ (pointSliceFiber (overcategoryVertex (Edge.id (spaces.ofKan X))) b)) :
    relStrictEquiv p E S n b (fiberπ₀Map (S.relObj n).point b pt₀) =
      π₀.mk (kanFiberBasepoint (strictEquatorPoint (liftedSpacesHom p) n)
        (b ≫ baseSectionsToLiftedXMap p E)) := by
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  let : Fibration (strictArrowOver (liftedSpacesHom p)
      (stdSimplex.isTerminalObj₀.from (Equator n))
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_fibArrow _ n
  obtain ⟨σ⟩ := compStruct_of_homMk_comp_eq (S.relTrunc n).comm
  have hStep : fiberπ₀Map (S.relObj n).point b pt₀ =
      fiberπ₀Map (S.relTrunc n).truncEdge b
        (fiberπ₀Map ((S.cones.fibJoin n).basePointEdge (fibJoinBase n) (fibJoinBase_proj n)) b pt₀) := by
    change _ = (fiberπ₀Map (S.relTrunc n).truncEdge b ∘ _) pt₀
    rw [← fiberπ₀Map_comp σ b]
  rw [hStep]
  dsimp only [relStrictEquiv, Equiv.trans_apply, strictOverIsoπ₀Equiv, Equiv.coe_fn_mk]
  rw [Equiv.ofBijective_symm_apply_apply]
  let eJA := fibJoinToArrowEdge p S n
  have heJA : homMk eJA = (S.cones.fibJoinToArrowIso n).hom := homMk_fibJoinToArrowEdge p S n
  have hBP : homMk ((S.cones.fibJoin n).basePointEdge (fibJoinBase n) (fibJoinBase_proj n)) ≫ homMk eJA =
      homMk ((S.cones.fibArrow n).basePointEdge (fibArrowBase n) (fibArrowBase_proj n)) := by
    rw [heJA, EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]
    dsimp only [ArrowConeBundle.fibJoinToArrowIso, asIso_hom, EdgeLimitCone.res,
      EdgeLimitCone.basePointHom, EdgeLimitCone.eval]
    exact edgeConeBasePoint_comp_resMap (spacesEdgeOfHom p)
      (S.cones.fibJoin n).cone (S.cones.fibJoin n).base_eq (S.cones.fibJoin n).isLimit
      (S.cones.fibArrow n).cone (S.cones.fibArrow n).base_eq (S.cones.fibArrow n).isLimit
      (fibArrowToJoin n) (fibArrowToJoin_proj n)
      (fibJoinBase n) (fibJoinBase_proj n) (fibArrowBase n) (fibArrowBase_proj n)
      (fibArrowToJoin_base n)
  obtain ⟨σJA⟩ := compStruct_of_homMk_comp_eq hBP
  have hJA_pt : fiberπ₀Map eJA b
      (fiberπ₀Map ((S.cones.fibJoin n).basePointEdge (fibJoinBase n) (fibJoinBase_proj n)) b pt₀) =
      fiberπ₀Map ((S.cones.fibArrow n).basePointEdge (fibArrowBase n) (fibArrowBase_proj n)) b pt₀ := by
    change (fiberπ₀Map eJA b ∘ _) pt₀ = _
    rw [← fiberπ₀Map_comp σJA b]
  change mapπ₀ (kanFiberMap (fibArrowStrictIso (liftedSpacesHom p) n).hom _)
    (coneFiberπ₀Equiv p E (stdSimplex.isTerminalObj₀.from (Equator n)) (boundaryLastVertex n)
      (S.cones.fibArrow n) b (fiberπ₀Map eJA b
        (fiberπ₀Map ((S.cones.fibJoin n).basePointEdge _ _) b pt₀))) = _
  rw [hJA_pt, coneFiberπ₀Equiv_basePoint]
  exact mapπ₀_kanFiberMap_basepoint _ _ _ (fibArrowStrictIso_point (liftedSpacesHom p) n) _

private theorem pullStrictEquiv_jMap (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (u : π₀ (pointSliceFiber (S.domObj n).obj b)) :
    pullStrictEquiv p E S n b (fiberπ₀Map (S.jMap n).edge b u) =
      mapπ₀ (kanFiberMap (strictPostcomposeMap (liftedSpacesHom p) (terminalBase (liftedY Y)) n)
        (b ≫ baseSectionsToLiftedXMap p E)) (domStrictEquiv p E S n b u) := by
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  let : Fibration (strictArrowOver (liftedSpacesHom p) (𝟙 (Equator n))
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_dom _ n
  let : Fibration (strictArrowOver (liftedSpacesHom p)
      (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u + 1}) ⟶ Equator n)
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))).hom :=
    fibration_strictArrowOver_pullConst p n
  obtain ⟨u₀, rfl⟩ := (fiberπ₀Map_bijective_of_isLocalizationMorphism_zero
    (S.domTrunc n).truncEdge (S.domTrunc n).isLoc b).2 u
  obtain ⟨mRaw', hmRaw⟩ := exists_edge_of_homotopyCategory_hom (S.cones.rawJ n)
  let mRaw : Edge (S.cones.domVertex n) (S.cones.pullVertex n) := mRaw'
  have hComm : homMk (S.domTrunc n).truncEdge ≫ homMk (S.jMap n).edge =
      homMk mRaw ≫ homMk (S.pullTrunc n).truncEdge := by
    change homMk (S.domTrunc n).truncEdge ≫ homMk (S.jMap n).edge =
      homMk mRaw' ≫ homMk (S.pullTrunc n).truncEdge
    rw [hmRaw]; exact truncPointedMorphism_comm (S.domTrunc n) (S.pullTrunc n) (S.cones.rawJ n) _
  obtain ⟨d', hd⟩ := exists_edge_of_homotopyCategory_hom (homMk (S.domTrunc n).truncEdge ≫ homMk (S.jMap n).edge)
  let d : Edge (S.cones.domVertex n) (S.pullObj n).obj := d'
  obtain ⟨σ₁⟩ := compStruct_of_homMk_comp_eq (hd.symm : homMk (S.domTrunc n).truncEdge ≫ homMk (S.jMap n).edge = homMk d)
  obtain ⟨σ₂⟩ := compStruct_of_homMk_comp_eq ((hComm.symm.trans hd.symm) :
    homMk mRaw ≫ homMk (S.pullTrunc n).truncEdge = homMk d)
  have hSwap : fiberπ₀Map (S.jMap n).edge b (fiberπ₀Map (S.domTrunc n).truncEdge b u₀) =
      fiberπ₀Map (S.pullTrunc n).truncEdge b (fiberπ₀Map mRaw b u₀) := by
    change (fiberπ₀Map (S.jMap n).edge b ∘ fiberπ₀Map (S.domTrunc n).truncEdge b) u₀ =
      (fiberπ₀Map (S.pullTrunc n).truncEdge b ∘ fiberπ₀Map mRaw b) u₀
    rw [← fiberπ₀Map_comp σ₁ b, ← fiberπ₀Map_comp σ₂ b]
  rw [hSwap]
  dsimp only [pullStrictEquiv, domStrictEquiv, Equiv.trans_apply, strictOverIsoπ₀Equiv, Equiv.coe_fn_mk]
  rw [Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_symm_apply_apply]
  rw [coneFiberπ₀Equiv_res p E (SSet.const (boundaryLastVertex n)) (𝟙 (Equator n)) (by simp)
    (boundaryLastVertex n) (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) (by simp)
    (S.cones.dom n) (S.cones.pull n) mRaw hmRaw b u₀]
  have hMap : (domStrictIso (liftedSpacesHom p) n).inv ≫
      strictArrowOverMap (liftedSpacesHom p) (i' := SSet.const (boundaryLastVertex n)) (i := 𝟙 (Equator n))
        (SSet.const (boundaryLastVertex n)) (𝟙 (Equator n))
        (by simp) (SSet.comp_const _ _) ≫
      (pullStrictIsoConst p n).hom =
      strictPostcomposeMap (liftedSpacesHom p) (terminalBase (liftedY Y)) n := by
    have hEq : strictArrowOverMap (liftedSpacesHom p) (i' := SSet.const (boundaryLastVertex n)) (i := 𝟙 (Equator n))
        (SSet.const (boundaryLastVertex n)) (𝟙 (Equator n))
        (by simp) (SSet.comp_const _ _) ≫
        (strictArrowOverPointIso (liftedSpacesHom p) (SSet.const (boundaryLastVertex n))
          const_zero_eq_id_point).hom =
      strictArrowOverMap (liftedSpacesHom p) (i' := SSet.const (boundaryLastVertex n)) (i := 𝟙 (Equator n))
        (SSet.const (boundaryLastVertex n)) (𝟙 (Equator n))
        (by simp) (Category.id_comp _) := by
      simpa only [strictArrowOverPointIso, Iso.refl_inv, Category.id_comp] using
        (strictArrowOverMap_pointIso (liftedSpacesHom p) (i' := SSet.const (boundaryLastVertex n)) (i := 𝟙 (Equator n))
          (SSet.const (boundaryLastVertex n)) (𝟙 (Equator n)) (by simp)
          (rfl : SSet.const (boundaryLastVertex n) = _) const_zero_eq_id_point
          (SSet.comp_const _ _) (Category.id_comp _))
    dsimp only [pullStrictIsoConst, Iso.trans_hom]
    rw [← Category.assoc (strictArrowOverMap _ _ _ _ _), hEq]
    exact strictArrowOverMap_pullToDom (liftedSpacesHom p) n
  rw [← kanFiberMap_comp_apply, ← kanFiberMap_comp_apply, ← hMap]
  simp only [Iso.hom_inv_id_assoc]

omit [Fibration p.hom] in
private theorem strictMap_i (n : ℕ) :
    strictArrowOverMap (liftedSpacesHom p) (𝟙 (Equator n))
        (stdSimplex.isTerminalObj₀.from (Upper n))
        (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)
        (Category.comp_id _) ≫
      strictArrowOverMap (liftedSpacesHom p) (i' := 𝟙 (Equator n)) (i := equatorUpper n)
        (𝟙 (Equator n)) (equatorUpper n) (by simp) (Category.comp_id _) ≫
      (domStrictIso (liftedSpacesHom p) n).hom =
      (fibArrowStrictIso (liftedSpacesHom p) n).hom ≫
      strictInclusionMap (liftedSpacesHom p) (terminalBase (liftedY Y)) n := by
  rw [← strictArrowOverMap_fibArrow_to_dom (liftedSpacesHom p) n, Iso.hom_inv_id_assoc]

private theorem domStrictEquiv_iMap_step1 (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (eTD : Edge (S.cones.hemiTgtVertex n) (S.cones.domVertex n))
    (heTD : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk eTD = (S.cones.hemiTgt n).res (S.cones.dom n) (domToHemiTgt n)
        (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
        (hemiTgtBase n) (hemiTgtBase_proj n) (domBase n) (domBase_proj n) (domToHemiTgt_base n))
    (v : π₀ (pointSliceFiber (S.cones.hemiTgtVertex n) b)) :
    letI : Fibration (strictArrowOver (liftedSpacesHom p) (𝟙 (Equator n))
        (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_dom _ n
    letI : Fibration (strictArrowOver (liftedSpacesHom p) (equatorUpper n)
        (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_hemiTgt _ n
    coneFiberπ₀Equiv p E (𝟙 (Equator n)) (boundaryLastVertex n) (S.cones.dom n) b (fiberπ₀Map eTD b v) =
      mapπ₀ (kanFiberMap (strictArrowOverMap (liftedSpacesHom p) (i' := 𝟙 (Equator n)) (i := equatorUpper n)
          (𝟙 (Equator n)) (equatorUpper n) (by simp) (Category.comp_id _))
        (b ≫ baseSectionsToLiftedXMap p E))
        (coneFiberπ₀Equiv p E (equatorUpper n) (boundaryLastVertex n) (S.cones.hemiTgt n) b v) := by
  let : Fibration (strictArrowOver (liftedSpacesHom p) (𝟙 (Equator n))
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_dom _ n
  let : Fibration (strictArrowOver (liftedSpacesHom p) (equatorUpper n)
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_hemiTgt _ n
  exact coneFiberπ₀Equiv_res p E (i' := 𝟙 (Equator n)) (i := equatorUpper n)
    (𝟙 (Equator n)) (equatorUpper n) (by simp)
    (boundaryLastVertex n) (boundaryLastVertex n) rfl
    (S.cones.hemiTgt n) (S.cones.dom n) eTD heTD b v

private theorem domStrictEquiv_iMap_step2 (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (eAT : Edge (S.cones.fibArrowVertex n) (S.cones.hemiTgtVertex n))
    (heAT : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk eAT = (S.cones.fibArrowToHemiTgtIso n).hom)
    (v : π₀ (pointSliceFiber (S.cones.fibArrowVertex n) b)) :
    letI : Fibration (strictArrowOver (liftedSpacesHom p) (equatorUpper n)
        (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_hemiTgt _ n
    letI : Fibration (strictArrowOver (liftedSpacesHom p)
        (stdSimplex.isTerminalObj₀.from (Equator n))
        (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_fibArrow _ n
    coneFiberπ₀Equiv p E (equatorUpper n) (boundaryLastVertex n) (S.cones.hemiTgt n) b (fiberπ₀Map eAT b v) =
      mapπ₀ (kanFiberMap (strictArrowOverMap (liftedSpacesHom p) (i' := equatorUpper n)
          (i := stdSimplex.isTerminalObj₀.from (Equator n))
          (𝟙 (Equator n)) (stdSimplex.isTerminalObj₀.from (Upper n))
          (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)
          (Category.comp_id _))
        (b ≫ baseSectionsToLiftedXMap p E))
        (coneFiberπ₀Equiv p E (stdSimplex.isTerminalObj₀.from (Equator n)) (boundaryLastVertex n)
          (S.cones.fibArrow n) b v) := by
  let : Fibration (strictArrowOver (liftedSpacesHom p) (equatorUpper n)
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_hemiTgt _ n
  let : Fibration (strictArrowOver (liftedSpacesHom p)
      (stdSimplex.isTerminalObj₀.from (Equator n))
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_fibArrow _ n
  exact coneFiberπ₀Equiv_res p E (i' := equatorUpper n)
    (i := stdSimplex.isTerminalObj₀.from (Equator n))
    (𝟙 (Equator n)) (stdSimplex.isTerminalObj₀.from (Upper n))
    (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)
    (boundaryLastVertex n) (boundaryLastVertex n) rfl
    (S.cones.fibArrow n) (S.cones.hemiTgt n) eAT heAT b v

omit [Fibration p.hom] in
private theorem domStrictEquiv_iMap_swap (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (u₀ : π₀ (pointSliceFiber (S.cones.fibJoinVertex n) b))
    (mRaw : Edge (S.cones.fibJoinVertex n) (S.cones.domVertex n))
    (hmRaw : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk mRaw = S.cones.rawI n) :
    fiberπ₀Map (S.iMap n).edge b (fiberπ₀Map (S.relTrunc n).truncEdge b u₀) =
      fiberπ₀Map (S.domTrunc n).truncEdge b (fiberπ₀Map mRaw b u₀) := by
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  have hComm : homMk (S.relTrunc n).truncEdge ≫ homMk (S.iMap n).edge =
      homMk mRaw ≫ homMk (S.domTrunc n).truncEdge := by
    rw [hmRaw]; exact truncPointedMorphism_comm (S.relTrunc n) (S.domTrunc n) (S.cones.rawI n) _
  obtain ⟨d, hd⟩ := exists_edge_homMk_eq (homMk (S.relTrunc n).truncEdge ≫ homMk (S.iMap n).edge)
  obtain ⟨σ₁⟩ := compStruct_of_homMk_comp_eq hd.symm
  obtain ⟨σ₂⟩ := compStruct_of_homMk_comp_eq (hComm.symm.trans hd.symm)
  change (fiberπ₀Map (S.iMap n).edge b ∘ fiberπ₀Map (S.relTrunc n).truncEdge b) u₀ =
    (fiberπ₀Map (S.domTrunc n).truncEdge b ∘ fiberπ₀Map mRaw b) u₀
  rw [← fiberπ₀Map_comp σ₁ b, ← fiberπ₀Map_comp σ₂ b]

omit [Fibration p.hom] in
private theorem domStrictEquiv_iMap_fac (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (u₀ : π₀ (pointSliceFiber (S.cones.fibJoinVertex n) b))
    (mRaw : Edge (S.cones.fibJoinVertex n) (S.cones.domVertex n))
    (hmRaw : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk mRaw = S.cones.rawI n)
    (eAT : Edge (S.cones.fibArrowVertex n) (S.cones.hemiTgtVertex n))
    (heAT : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk eAT = (S.cones.fibArrowToHemiTgtIso n).hom)
    (eTD : Edge (S.cones.hemiTgtVertex n) (S.cones.domVertex n))
    (heTD : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk eTD = (S.cones.hemiTgt n).res (S.cones.dom n) (domToHemiTgt n)
        (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
        (hemiTgtBase n) (hemiTgtBase_proj n) (domBase n) (domBase_proj n) (domToHemiTgt_base n)) :
    fiberπ₀Map mRaw b u₀ =
      fiberπ₀Map eTD b (fiberπ₀Map eAT b (fiberπ₀Map (fibJoinToArrowEdge p S n) b u₀)) :=
  fiberπ₀Map_comp₃ (fibJoinToArrowEdge p S n) eAT eTD mRaw (by
    let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
    rw [homMk_fibJoinToArrowEdge, heAT, heTD, hmRaw, rawI_eq]) b u₀

omit [Fibration p.hom] in
private theorem domStrictEquiv_iMap_fib (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (u₀ : π₀ (pointSliceFiber (S.cones.fibJoinVertex n) b))
    (eAT : Edge (S.cones.fibArrowVertex n) (S.cones.hemiTgtVertex n))
    (heAT : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk eAT = (S.cones.fibArrowToHemiTgtIso n).hom)
    (eTD : Edge (S.cones.hemiTgtVertex n) (S.cones.domVertex n))
    (heTD : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk eTD = (S.cones.hemiTgt n).res (S.cones.dom n) (domToHemiTgt n)
        (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
        (hemiTgtBase n) (hemiTgtBase_proj n) (domBase n) (domBase_proj n) (domToHemiTgt_base n)) :
    fiberπ₀Map (S.iMap n).edge b (fiberπ₀Map (S.relTrunc n).truncEdge b u₀) =
      fiberπ₀Map (S.domTrunc n).truncEdge b
        (fiberπ₀Map eTD b (fiberπ₀Map eAT b (fiberπ₀Map (fibJoinToArrowEdge p S n) b u₀))) := by
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨mRaw, hmRaw⟩ := exists_edge_homMk_eq (S.cones.rawI n)
  rw [domStrictEquiv_iMap_swap p S n b u₀ mRaw hmRaw,
    domStrictEquiv_iMap_fac p S n b u₀ mRaw hmRaw eAT heAT eTD heTD]

private theorem domStrictEquiv_iMap (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (u : π₀ (pointSliceFiber (S.relObj n).obj b)) :
    domStrictEquiv p E S n b (fiberπ₀Map (S.iMap n).edge b u) =
      mapπ₀ (kanFiberMap (strictInclusionMap (liftedSpacesHom p) (terminalBase (liftedY Y)) n)
        (b ≫ baseSectionsToLiftedXMap p E)) (relStrictEquiv p E S n b u) := by
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  let : Fibration (strictArrowOver (liftedSpacesHom p) (𝟙 (Equator n))
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_dom _ n
  let : Fibration (strictArrowOver (liftedSpacesHom p) (equatorUpper n)
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_hemiTgt _ n
  let : Fibration (strictArrowOver (liftedSpacesHom p)
      (stdSimplex.isTerminalObj₀.from (Equator n))
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_fibArrow _ n
  obtain ⟨u₀, rfl⟩ := (fiberπ₀Map_bijective_of_isLocalizationMorphism_zero
    (S.relTrunc n).truncEdge (S.relTrunc n).isLoc b).2 u
  obtain ⟨eAT, heAT⟩ := exists_edge_homMk_eq (S.cones.fibArrowToHemiTgtIso n).hom
  obtain ⟨eTD, heTD⟩ := exists_edge_homMk_eq
    ((S.cones.hemiTgt n).res (S.cones.dom n) (domToHemiTgt n)
      (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
      (hemiTgtBase n) (hemiTgtBase_proj n) (domBase n) (domBase_proj n) (domToHemiTgt_base n))
  rw [domStrictEquiv_iMap_fib p S n b u₀ eAT heAT eTD heTD, domStrictEquiv_trunc, relStrictEquiv_trunc]
  have hRes1 := domStrictEquiv_iMap_step1 p E S n b eTD heTD
    (fiberπ₀Map eAT b (fiberπ₀Map (fibJoinToArrowEdge p S n) b u₀))
  have hRes2 := domStrictEquiv_iMap_step2 p E S n b eAT heAT
    (fiberπ₀Map (fibJoinToArrowEdge p S n) b u₀)
  rw [hRes1, hRes2, ← kanFiberMap_comp_apply, ← kanFiberMap_comp_apply,
    ← kanFiberMap_comp_apply, strictMap_i p n]

private abbrev hemiSrcBaseVert (n : ℕ) : (Lower.{u + 1} n) _⦋0⦌ :=
  (equatorLower n).app (op ⦋0⦌) (boundaryLastVertex n)

private theorem lowerPoint_const_eq (n : ℕ) :
    SSet.const (hemiSrcBaseVert.{u} n) = lowerPoint.{u + 1} n := by
  dsimp only [hemiSrcBaseVert, lowerPoint]
  rw [← SSet.const_comp]

private def hemiSrcIsoConst (n : ℕ) :
    strictArrowOver (liftedSpacesHom p) (lowerSphere n)
      (SSet.const (hemiSrcBaseVert.{u} n)) ≅
      strictHemisphereSourceOver (liftedSpacesHom p) (terminalBase (liftedY Y)) n :=
  strictArrowOverPointIso (liftedSpacesHom p) (lowerSphere n) (lowerPoint_const_eq n) ≪≫
    hemiSrcStrictIso (liftedSpacesHom p) n

omit [Fibration p.hom] in
private theorem strictMap_pull (n : ℕ) :
    strictArrowOverMap (liftedSpacesHom p)
        (i' := SSet.const (boundaryLastVertex (n + 1))) (i := lowerSphere n)
        (lowerPoint n) (𝟙 (Sphere n))
        (by rw [Category.comp_id]; exact equatorLastVertex_lowerSphere n)
        (by rw [const_zero_eq_id_point, Category.id_comp, lowerPoint_const_eq n]) ≫
      (pullStrictIsoConst p (n + 1)).hom =
      (hemiSrcIsoConst p n).hom ≫
      strictSourcePullbackComparison (liftedSpacesHom p) (terminalBase (liftedY Y)) n := by
  rw [← Iso.inv_comp_eq]
  have hK := strictArrowOverMap_pointIso (liftedSpacesHom p)
    (i' := SSet.const (boundaryLastVertex (n + 1))) (i := lowerSphere n)
    (lowerPoint n) (𝟙 (Sphere n))
    (by rw [Category.comp_id]; exact equatorLastVertex_lowerSphere n)
    (lowerPoint_const_eq n) const_zero_eq_id_point
    (by rw [const_zero_eq_id_point, Category.id_comp, lowerPoint_const_eq n]) (Category.id_comp _)
  have hAssoc : (strictArrowOverPointIso (liftedSpacesHom p) (lowerSphere n) (lowerPoint_const_eq n)).inv ≫
        strictArrowOverMap (liftedSpacesHom p) (i' := SSet.const (boundaryLastVertex (n + 1)))
          (i := lowerSphere n) (lowerPoint n) (𝟙 (Sphere n))
          (by rw [Category.comp_id]; exact equatorLastVertex_lowerSphere n)
          (by rw [const_zero_eq_id_point, Category.id_comp, lowerPoint_const_eq n]) ≫
        (strictArrowOverPointIso (liftedSpacesHom p) (SSet.const (boundaryLastVertex (n + 1)))
          const_zero_eq_id_point).hom ≫
        (pullStrictIso (liftedSpacesHom p) (n + 1)).hom =
      strictArrowOverMap (liftedSpacesHom p) (i' := SSet.const (boundaryLastVertex (n + 1)))
        (i := lowerSphere n) (lowerPoint n) (𝟙 (Sphere n))
        (by rw [Category.comp_id]; exact equatorLastVertex_lowerSphere n)
        (Category.id_comp _) ≫
      (pullStrictIso (liftedSpacesHom p) (n + 1)).hom := by
    have h1 := congrArg (· ≫ (pullStrictIso (liftedSpacesHom p) (n + 1)).hom) hK
    simpa only [Category.assoc] using h1
  dsimp only [hemiSrcIsoConst, pullStrictIsoConst, Iso.trans_hom, Iso.trans_inv]
  have hA1 : ((hemiSrcStrictIso (liftedSpacesHom p) n).inv ≫
      (strictArrowOverPointIso (liftedSpacesHom p) (lowerSphere n) (lowerPoint_const_eq n)).inv) ≫
      strictArrowOverMap (liftedSpacesHom p) (i' := SSet.const (boundaryLastVertex (n + 1)))
        (i := lowerSphere n) (lowerPoint n) (𝟙 (Sphere n))
        (by rw [Category.comp_id]; exact equatorLastVertex_lowerSphere n)
        (by rw [const_zero_eq_id_point, Category.id_comp, lowerPoint_const_eq n]) ≫
      (strictArrowOverPointIso (liftedSpacesHom p) (SSet.const (boundaryLastVertex (n + 1)))
        const_zero_eq_id_point).hom ≫
      (pullStrictIso (liftedSpacesHom p) (n + 1)).hom =
      (hemiSrcStrictIso (liftedSpacesHom p) n).inv ≫
      ((strictArrowOverPointIso (liftedSpacesHom p) (lowerSphere n) (lowerPoint_const_eq n)).inv ≫
        strictArrowOverMap (liftedSpacesHom p) (i' := SSet.const (boundaryLastVertex (n + 1)))
          (i := lowerSphere n) (lowerPoint n) (𝟙 (Sphere n))
          (by rw [Category.comp_id]; exact equatorLastVertex_lowerSphere n)
          (by rw [const_zero_eq_id_point, Category.id_comp, lowerPoint_const_eq n]) ≫
        (strictArrowOverPointIso (liftedSpacesHom p) (SSet.const (boundaryLastVertex (n + 1)))
          const_zero_eq_id_point).hom ≫
        (pullStrictIso (liftedSpacesHom p) (n + 1)).hom) :=
    Category.assoc _ _ _
  exact hA1.trans ((congrArg ((hemiSrcStrictIso (liftedSpacesHom p) n).inv ≫ ·) hAssoc).trans
    (strictArrowOverMap_pullToHemiSrc (liftedSpacesHom p) n))

omit [Fibration p.hom] in
private theorem strictMap_hemi (n : ℕ) :
    strictArrowOverMap (liftedSpacesHom p) (i' := equatorUpper n) (i := lowerSphere n)
        (equatorLower n) (upperSphere n) (isPushout_hemispheres n).w
        (lowerPoint_const_eq n).symm ≫
      (hemiTgtStrictIso (liftedSpacesHom p) n).hom =
      (hemiSrcIsoConst p n).hom ≫
      strictBoundaryRestriction (liftedSpacesHom p) (terminalBase (liftedY Y)) n := by
  rw [← Iso.inv_comp_eq]
  have hK : (strictArrowOverPointIso (liftedSpacesHom p) (lowerSphere n) (lowerPoint_const_eq n)).inv ≫
      strictArrowOverMap (liftedSpacesHom p) (i' := equatorUpper n) (i := lowerSphere n)
        (equatorLower n) (upperSphere n) (isPushout_hemispheres n).w
        (lowerPoint_const_eq n).symm =
      strictArrowOverMap (liftedSpacesHom p) (i' := equatorUpper n) (i := lowerSphere n)
        (equatorLower n) (upperSphere n) (isPushout_hemispheres n).w rfl := by
    simpa only [strictArrowOverPointIso, Iso.refl_hom, Category.comp_id] using
      (strictArrowOverMap_pointIso (liftedSpacesHom p) (i' := equatorUpper n) (i := lowerSphere n)
        (equatorLower n) (upperSphere n) (isPushout_hemispheres n).w
        (lowerPoint_const_eq n) (rfl : SSet.const (boundaryLastVertex n) = _)
        (lowerPoint_const_eq n).symm rfl)
  dsimp only [hemiSrcIsoConst, Iso.trans_inv]
  rw [Category.assoc, ← Category.assoc (strictArrowOverPointIso _ _ _).inv, hK]
  exact strictArrowOverMap_hemiTgtToHemiSrc (liftedSpacesHom p) n

private theorem fibration_strictArrowOver_hemiSrcConst (n : ℕ) :
    Fibration (strictArrowOver (liftedSpacesHom p) (lowerSphere n)
      (SSet.const (hemiSrcBaseVert.{u} n))).hom := by
  rw [lowerPoint_const_eq n]
  exact fibration_strictArrowOver_hemiSrc (liftedSpacesHom p) n

omit [Fibration p.hom] in
private theorem relStrictEquiv_δMap_swap (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (u₀ : π₀ (pointSliceFiber (S.cones.pullVertex (n + 1)) b))
    (mRaw : Edge (S.cones.pullVertex (n + 1)) (S.cones.fibJoinVertex n))
    (hmRaw : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk mRaw = S.cones.rawδ n) :
    fiberπ₀Map (S.δMap n).edge b (fiberπ₀Map (S.pullTrunc (n + 1)).truncEdge b u₀) =
      fiberπ₀Map (S.relTrunc n).truncEdge b (fiberπ₀Map mRaw b u₀) := by
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  have hComm : homMk (S.pullTrunc (n + 1)).truncEdge ≫ homMk (S.δMap n).edge =
      homMk mRaw ≫ homMk (S.relTrunc n).truncEdge := by
    rw [hmRaw]; exact truncPointedMorphism_comm (S.pullTrunc (n + 1)) (S.relTrunc n) (S.cones.rawδ n) _
  obtain ⟨d, hd⟩ := exists_edge_homMk_eq (homMk (S.pullTrunc (n + 1)).truncEdge ≫ homMk (S.δMap n).edge)
  obtain ⟨σ₁⟩ := compStruct_of_homMk_comp_eq hd.symm
  obtain ⟨σ₂⟩ := compStruct_of_homMk_comp_eq (hComm.symm.trans hd.symm)
  change (fiberπ₀Map (S.δMap n).edge b ∘ fiberπ₀Map (S.pullTrunc (n + 1)).truncEdge b) u₀ =
    (fiberπ₀Map (S.relTrunc n).truncEdge b ∘ fiberπ₀Map mRaw b) u₀
  rw [← fiberπ₀Map_comp σ₁ b, ← fiberπ₀Map_comp σ₂ b]

private theorem relStrictEquiv_δMap_lhs (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (eAT : Edge (S.cones.fibArrowVertex n) (S.cones.hemiTgtVertex n))
    (heAT : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk eAT = (S.cones.fibArrowToHemiTgtIso n).hom)
    (v : π₀ (pointSliceFiber (S.cones.fibArrowVertex n) b)) :
    letI : Fibration (strictArrowOver (liftedSpacesHom p) (equatorUpper n)
        (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_hemiTgt _ n
    letI : Fibration (strictArrowOver (liftedSpacesHom p)
        (stdSimplex.isTerminalObj₀.from (Equator n))
        (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_fibArrow _ n
    mapπ₀ (kanFiberMap (strictTargetComparison (liftedSpacesHom p) (terminalBase (liftedY Y)) n)
        (b ≫ baseSectionsToLiftedXMap p E))
      (mapπ₀ (kanFiberMap (fibArrowStrictIso (liftedSpacesHom p) n).hom
          (b ≫ baseSectionsToLiftedXMap p E))
        (coneFiberπ₀Equiv p E (stdSimplex.isTerminalObj₀.from (Equator n)) (boundaryLastVertex n)
          (S.cones.fibArrow n) b v)) =
      mapπ₀ (kanFiberMap (hemiTgtStrictIso (liftedSpacesHom p) n).hom
          (b ≫ baseSectionsToLiftedXMap p E))
        (coneFiberπ₀Equiv p E (equatorUpper n) (boundaryLastVertex n)
          (S.cones.hemiTgt n) b (fiberπ₀Map eAT b v)) := by
  let : Fibration (strictArrowOver (liftedSpacesHom p) (equatorUpper n)
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_hemiTgt _ n
  let : Fibration (strictArrowOver (liftedSpacesHom p)
      (stdSimplex.isTerminalObj₀.from (Equator n))
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_fibArrow _ n
  rw [domStrictEquiv_iMap_step2 p E S n b eAT heAT v,
    ← kanFiberMap_comp_apply, ← kanFiberMap_comp_apply, ← strictArrowOverMap_fibArrowToHemiTgt]
  simp only [Iso.hom_inv_id_assoc]

private theorem relStrictEquiv_δMap_pull (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (eSP : Edge (S.cones.hemiSrcVertex n) (S.cones.pullVertex (n + 1)))
    (heSP : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk eSP = (S.cones.hemiSrcToPullIso n).hom)
    (s₀ : π₀ (pointSliceFiber (S.cones.hemiSrcVertex n) b)) :
    letI : Fibration (strictArrowOver (liftedSpacesHom p)
        (SSet.const (boundaryLastVertex (n + 1)) : (Δ[0] : SSet.{u + 1}) ⟶ Equator (n + 1))
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))).hom :=
      fibration_strictArrowOver_pullConst p (n + 1)
    letI : Fibration (strictArrowOver (liftedSpacesHom p) (lowerSphere n)
        (SSet.const (hemiSrcBaseVert.{u} n))).hom :=
      fibration_strictArrowOver_hemiSrcConst p n
    mapπ₀ (kanFiberMap (pullStrictIsoConst p (n + 1)).hom (b ≫ baseSectionsToLiftedXMap p E))
      (coneFiberπ₀Equiv p E (SSet.const (boundaryLastVertex (n + 1))) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
        (S.cones.pull (n + 1)) b (fiberπ₀Map eSP b s₀)) =
      mapπ₀ (kanFiberMap (strictSourcePullbackComparison (liftedSpacesHom p) (terminalBase (liftedY Y)) n)
        (b ≫ baseSectionsToLiftedXMap p E))
      (mapπ₀ (kanFiberMap (hemiSrcIsoConst p n).hom (b ≫ baseSectionsToLiftedXMap p E))
        (coneFiberπ₀Equiv p E (lowerSphere n) (hemiSrcBaseVert.{u} n)
          (S.cones.hemiSrc n) b s₀)) := by
  let : Fibration (strictArrowOver (liftedSpacesHom p)
      (SSet.const (boundaryLastVertex (n + 1)) : (Δ[0] : SSet.{u + 1}) ⟶ Equator (n + 1))
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))).hom :=
    fibration_strictArrowOver_pullConst p (n + 1)
  let : Fibration (strictArrowOver (liftedSpacesHom p) (lowerSphere n)
      (SSet.const (hemiSrcBaseVert.{u} n))).hom :=
    fibration_strictArrowOver_hemiSrcConst p n
  have hRes := coneFiberπ₀Equiv_res p E (i' := SSet.const (boundaryLastVertex (n + 1)))
    (i := lowerSphere n) (lowerPoint n) (𝟙 (Sphere n))
    (by rw [Category.comp_id]; exact equatorLastVertex_lowerSphere n)
    (hemiSrcBaseVert.{u} n) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    (by
      change (lowerPoint n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = hemiSrcBaseVert.{u} n
      dsimp only [lowerPoint, hemiSrcBaseVert]
      rw [NatTrans.comp_app, types_comp_apply]; rfl)
    (S.cones.hemiSrc n) (S.cones.pull (n + 1)) eSP heSP b s₀
  rw [hRes, ← kanFiberMap_comp_apply, ← kanFiberMap_comp_apply, strictMap_pull p n]

private theorem relStrictEquiv_δMap_hemi (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (eST : Edge (S.cones.hemiSrcVertex n) (S.cones.hemiTgtVertex n))
    (heST : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk eST = (S.cones.hemiSrc n).res (S.cones.hemiTgt n) (hemiTgtToHemiSrc n)
        (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
        (hemiSrcBase n) (hemiSrcBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
        (hemiTgtToHemiSrc_base n))
    (s₀ : π₀ (pointSliceFiber (S.cones.hemiSrcVertex n) b)) :
    letI : Fibration (strictArrowOver (liftedSpacesHom p) (equatorUpper n)
        (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_hemiTgt _ n
    letI : Fibration (strictArrowOver (liftedSpacesHom p) (lowerSphere n)
        (SSet.const (hemiSrcBaseVert.{u} n))).hom :=
      fibration_strictArrowOver_hemiSrcConst p n
    mapπ₀ (kanFiberMap (hemiTgtStrictIso (liftedSpacesHom p) n).hom (b ≫ baseSectionsToLiftedXMap p E))
      (coneFiberπ₀Equiv p E (equatorUpper n) (boundaryLastVertex n)
        (S.cones.hemiTgt n) b (fiberπ₀Map eST b s₀)) =
      mapπ₀ (kanFiberMap (strictBoundaryRestriction (liftedSpacesHom p) (terminalBase (liftedY Y)) n)
        (b ≫ baseSectionsToLiftedXMap p E))
      (mapπ₀ (kanFiberMap (hemiSrcIsoConst p n).hom (b ≫ baseSectionsToLiftedXMap p E))
        (coneFiberπ₀Equiv p E (lowerSphere n) (hemiSrcBaseVert.{u} n)
          (S.cones.hemiSrc n) b s₀)) := by
  let : Fibration (strictArrowOver (liftedSpacesHom p) (equatorUpper n)
      (SSet.const (boundaryLastVertex n))).hom := fibration_strictArrowOver_hemiTgt _ n
  let : Fibration (strictArrowOver (liftedSpacesHom p) (lowerSphere n)
      (SSet.const (hemiSrcBaseVert.{u} n))).hom :=
    fibration_strictArrowOver_hemiSrcConst p n
  have hRes := coneFiberπ₀Equiv_res p E (i' := equatorUpper n) (i := lowerSphere n)
    (equatorLower n) (upperSphere n) (isPushout_hemispheres n).w
    (hemiSrcBaseVert.{u} n) (boundaryLastVertex n) rfl
    (S.cones.hemiSrc n) (S.cones.hemiTgt n) eST heST b s₀
  rw [hRes, ← kanFiberMap_comp_apply, ← kanFiberMap_comp_apply, strictMap_hemi p n]

private theorem relStrictEquiv_δMap (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    (S : RelativeHomotopySeq (spacesEdgeOfHom p)) (n : ℕ)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (u : π₀ (pointSliceFiber (S.pullObj (n + 1)).obj b)) :
    relStrictEquiv p E S n b (fiberπ₀Map (S.δMap n).edge b u) =
      strictFiberBoundaryComponents (liftedSpacesHom p) (terminalBase (liftedY Y)) n
        (b ≫ baseSectionsToLiftedXMap p E) (pullStrictEquiv p E S (n + 1) b u) := by
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  let : WeakEquivalence (kanFiberMap
      (strictTargetComparison (liftedSpacesHom p) (terminalBase (liftedY Y)) n)
      (b ≫ baseSectionsToLiftedXMap p E)) :=
    weakEquivalence_kanFiberMap_targetComparison (liftedSpacesHom p) (terminalBase (liftedY Y)) n _
  obtain ⟨eSP, heSP⟩ := exists_edge_homMk_eq (S.cones.hemiSrcToPullIso n).hom
  have hBijSP : Function.Bijective (fiberπ₀Map eSP b) :=
    fiberπ₀Map_bijective_of_isIso eSP
      (by rw [heSP]; exact inferInstanceAs (IsIso (S.cones.hemiSrcToPullIso n).hom)) b
  obtain ⟨u₀, rfl⟩ := (fiberπ₀Map_bijective_of_isLocalizationMorphism_zero
    (S.pullTrunc (n + 1)).truncEdge (S.pullTrunc (n + 1)).isLoc b).2 u
  obtain ⟨s₀, rfl⟩ := hBijSP.2 u₀
  obtain ⟨mRaw, hmRaw⟩ := exists_edge_homMk_eq (S.cones.rawδ n)
  obtain ⟨eAT, heAT⟩ := exists_edge_homMk_eq (S.cones.fibArrowToHemiTgtIso n).hom
  obtain ⟨eST, heST⟩ := exists_edge_homMk_eq
    ((S.cones.hemiSrc n).res (S.cones.hemiTgt n) (hemiTgtToHemiSrc n)
      (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
      (hemiSrcBase n) (hemiSrcBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
      (hemiTgtToHemiSrc_base n))
  rw [relStrictEquiv_δMap_swap p S n b (fiberπ₀Map eSP b s₀) mRaw hmRaw,
    relStrictEquiv_trunc, pullStrictEquiv_trunc]
  have hCompFib : fiberπ₀Map eAT b
      (fiberπ₀Map (fibJoinToArrowEdge p S n) b (fiberπ₀Map mRaw b (fiberπ₀Map eSP b s₀))) =
      fiberπ₀Map eST b s₀ :=
    (fiberπ₀Map_comp₄ eSP mRaw (fibJoinToArrowEdge p S n) eAT eST (by
      rw [heSP, hmRaw, homMk_fibJoinToArrowEdge, heAT, heST, rawδ_comp_eq]) b s₀).symm
  apply (bijective_mapComponents_of_weakEquivalence
    (kanFiberMap (strictTargetComparison (liftedSpacesHom p) (terminalBase (liftedY Y)) n)
      (b ≫ baseSectionsToLiftedXMap p E))).1
  rw [relStrictEquiv_δMap_lhs p E S n b eAT heAT, hCompFib,
    relStrictEquiv_δMap_pull p E S n b eSP heSP s₀,
    strictFiberBoundaryComponents_apply,
    relStrictEquiv_δMap_hemi p E S n b eST heST s₀]

/-- **Exactness of `RelativeHomotopySeq (spacesEdgeOfHom p)` for any Kan fibration `p : X ⟶ Y`
in `KanCat.{u}`** at all three positions in every degree `n : ℕ`. -/
theorem isExact_of_fibration (S : RelativeHomotopySeq (spacesEdgeOfHom p)) :
    (∀ n : ℕ, IsExactPointedPair (S.iMap n) (S.jMap n)) ∧
    (∀ n : ℕ, IsExactPointedPair (S.jMap (n + 1)) (S.δMap n)) ∧
    (∀ n : ℕ, IsExactPointedPair (S.δMap n) (S.iMap n)) := by
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨E⟩ := exists_arrowFiber_sectionEquivalence (spacesEdgeOfHom p)
  have hLim : ∀ {K : SSet.{u + 1}} [K.Finite] (π : K ⟶ (Δ[1] : SSet.{u + 1})),
      Nonempty (EdgeLimitCone (spacesEdgeOfHom p) π) := fun {K} _ π ↦ by
    obtain ⟨q, hq, hL⟩ := isInfinityTopos_spaces.{u}.connectivityAmbient.exists_isLimitDiagram K
      (edgeDiagram (spacesEdgeOfHom p) π)
    exact ⟨⟨q, hq, hL⟩⟩
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · refine isExactPointedPair_pointSlice_spaces_of_fiberwise (S.iMap n) (S.jMap n)
      (S.isTruncatedObject_pull n) (S.iMap_comp_jMap_eq_terminal (hLim _) n) fun b pt₀ y hy ↦ ?_
    have hEq := (strictKan_longExactSequence (liftedSpacesHom p) (terminalBase (liftedY Y))
      (b ≫ baseSectionsToLiftedXMap p E)).2.1 n (domStrictEquiv p E S n b y)
    have h0 : mapπ₀ (kanFiberMap (strictPostcomposeMap (liftedSpacesHom p) (terminalBase (liftedY Y)) n)
        (b ≫ baseSectionsToLiftedXMap p E)) (domStrictEquiv p E S n b y) =
        π₀.mk (kanFiberBasepoint (strictPulledBackEquatorPoint (liftedSpacesHom p)
          (terminalBase (liftedY Y)) n) (b ≫ baseSectionsToLiftedXMap p E)) := by
      rw [← pullStrictEquiv_jMap p E S n b y, hy, pullStrictEquiv_basePoint]
    obtain ⟨α', hα'⟩ := hEq.1 h0
    refine ⟨(relStrictEquiv p E S n b).symm α', (domStrictEquiv p E S n b).injective ?_⟩
    rw [domStrictEquiv_iMap, Equiv.apply_symm_apply, hα']
  · let : (Upper.{u + 1} n).Finite := finite_upper n
    refine isExactPointedPair_pointSlice_spaces_of_fiberwise (S.jMap (n + 1)) (S.δMap n)
      (S.isTruncatedObject_rel n) (S.jMap_comp_δMap_eq_terminal n (hLim _)) fun b pt₀ y hy ↦ ?_
    have hEq := (strictKan_longExactSequence (liftedSpacesHom p) (terminalBase (liftedY Y))
      (b ≫ baseSectionsToLiftedXMap p E)).1 n (pullStrictEquiv p E S (n + 1) b y)
    have h0 : strictFiberBoundaryComponents (liftedSpacesHom p) (terminalBase (liftedY Y)) n
        (b ≫ baseSectionsToLiftedXMap p E) (pullStrictEquiv p E S (n + 1) b y) =
        π₀.mk (kanFiberBasepoint (strictEquatorPoint (liftedSpacesHom p) n)
          (b ≫ baseSectionsToLiftedXMap p E)) := by
      rw [← relStrictEquiv_δMap p E S n b y, hy, relStrictEquiv_basePoint]
    obtain ⟨β', hβ'⟩ := hEq.1 h0
    refine ⟨(domStrictEquiv p E S (n + 1) b).symm β', (pullStrictEquiv p E S (n + 1) b).injective ?_⟩
    rw [pullStrictEquiv_jMap, Equiv.apply_symm_apply, hβ']
  · let : (Lower.{u + 1} n).Finite := finite_lower n
    refine isExactPointedPair_pointSlice_spaces_of_fiberwise (S.δMap n) (S.iMap n)
      (S.isTruncatedObject_dom n) (S.δMap_comp_iMap_eq_terminal n (hLim _)) fun b pt₀ y hy ↦ ?_
    have hEq := (strictKan_longExactSequence (liftedSpacesHom p) (terminalBase (liftedY Y))
      (b ≫ baseSectionsToLiftedXMap p E)).2.2.1 n (relStrictEquiv p E S n b y)
    have h0 : mapπ₀ (kanFiberMap (strictInclusionMap (liftedSpacesHom p) (terminalBase (liftedY Y)) n)
        (b ≫ baseSectionsToLiftedXMap p E)) (relStrictEquiv p E S n b y) =
        π₀.mk (kanFiberBasepoint (strictEquatorPoint (liftedSpacesHom p ≫ terminalBase (liftedY Y)) n)
          (b ≫ baseSectionsToLiftedXMap p E)) := by
      rw [← domStrictEquiv_iMap p E S n b y, hy, domStrictEquiv_basePoint]
    obtain ⟨γ', hγ'⟩ := hEq.1 h0
    refine ⟨(pullStrictEquiv p E S (n + 1) b).symm γ', (relStrictEquiv p E S n b).injective ?_⟩
    rw [relStrictEquiv_δMap, Equiv.apply_symm_apply, hγ']

end KanFibrationExactness

end

end HigherToposTheory.RelativeHomotopySequence
