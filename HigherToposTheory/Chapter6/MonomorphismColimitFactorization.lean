module

public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
public import HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.CechTruncation
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter6.MonomorphismCriteria

/-!
# Maps out of a colimit into a subobject

Let `e : x ⟶ y` be a monomorphism of an ∞-category. A morphism from a colimit to `y` factors through
`e` as soon as its restrictions to the values of the diagram do
(`IsColimitDiagram.exists_factorization_of_isMonomorphism`). In the overcategory of `y` this says
that a colimit of objects that map to a `(-1)`-truncated object maps to it too.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal IsInitial boundaryLastVertex boundaryFirstVertex
  isInitial_iff_boundary rightAnodyneExtensions rightAnodyneExtensions_simplicialJoinInr_point
  exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem stdSimplex_map_tensorHomOf_δ_id (i : Fin 2) :
    stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌)) =
      (stdSimplex.δ i.castSucc : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
  rw [CosimplicialObject.δ]
  congr 1
  ext j : 3
  fin_cases i <;> fin_cases j <;> rfl

private theorem δ_comp_simplicialJoinStdIso_one_zero_inv (i : Fin 2) :
    stdSimplex.δ i.castSucc ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id, stdSimplex_map_tensorHomOf_δ_id] at h
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

/-- A morphism of `C_{/x}` from `m : a ⟶ x` to `n : b ⟶ x` gives a factorization of `m` through `n`.
This is a private copy of a lemma of pull request #1064, which is not on `main`. -/
private theorem exists_factorization_of_edge_overcategoryVertex {C : SSet.{u}} {x a b : C _⦋0⦌}
    {m : SSet.Edge a x} {n : SSet.Edge b x}
    (e : SSet.Edge (overcategoryVertex m) (overcategoryVertex n)) :
    ∃ h : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b, h ≫ homMk n = homMk m := by
  let J := (simplicialOvercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) Δ[1]
    (SSet.yonedaEquiv.symm e.edge)).val
  have hJ (i : Fin 2) {v} (hv : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).δ i
      e.edge = v) :
      simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ J =
        (simplicialOvercategoryVertexEquiv _ v).val := by
    rw [← simplicialOvercategoryHomEquiv_naturality, stdSimplex.δ_comp_yonedaEquiv_symm, hv,
      simplicialOvercategoryVertexEquiv_apply_val]
  let σ : (Δ[2] : SSet.{u}) ⟶ C := (simplicialJoinStdIso 1 0).inv ≫ J
  have hσ (i : Fin 2) {c : C _⦋0⦌} (k : SSet.Edge c x)
      (hv : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).δ i e.edge =
        overcategoryVertex k) :
      C.δ i.castSucc (SSet.yonedaEquiv σ) = k.edge := by
    have : stdSimplex.δ i.castSucc ≫ σ = SSet.yonedaEquiv.symm k.edge := by
      dsimp only [σ]
      rw [← Category.assoc, δ_comp_simplicialJoinStdIso_one_zero_inv, Category.assoc, hJ i hv,
        simplicialOvercategoryVertexEquiv_overcategoryVertex, Iso.inv_hom_id_assoc]
    rw [← stdSimplex.yonedaEquiv_δ_comp, this, Equiv.apply_symm_apply]
  have h₀ := hσ 0 n (by rw [e.tgt_eq])
  have h₁ := hσ 1 m (by rw [e.src_eq])
  let he : SSet.Edge a b := SSet.Edge.mk (C.δ 2 (SSet.yonedaEquiv σ)) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        stdSimplex_δ_one_δ_two, Category.assoc, stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.yonedaEquiv_δ_comp]
      exact (congrArg (C.δ 1) h₁).trans m.src_eq) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        stdSimplex_δ_zero_δ_two, Category.assoc, stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.yonedaEquiv_δ_comp]
      exact (congrArg (C.δ 1) h₀).trans n.src_eq)
  exact ⟨homMk he, SSet.HomotopyCategory.homMk_comp_homMk
    (SSet.Edge.CompStruct.mk (SSet.yonedaEquiv σ) rfl h₀ h₁)⟩

private theorem stdSimplex_map_inr'_one_zero :
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) =
      (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
  rw [CosimplicialObject.δ, CosimplicialObject.δ, ← Functor.map_comp]
  congr 1
  ext j : 3
  fin_cases j
  rfl

/-- A factorization of `m : a ⟶ x` through `n : b ⟶ x` gives a morphism `m ⟶ n` of `C_{/x}`. This is
a private copy of a lemma of pull request #1064. -/
private theorem nonempty_edge_overcategoryVertex_of_factorization {C : SSet.{u}} [C.Quasicategory]
    {x a b : C _⦋0⦌} {m : SSet.Edge a x} {n : SSet.Edge b x}
    (h : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) (hh : h ≫ homMk n = homMk m) :
    Nonempty (SSet.Edge (overcategoryVertex m) (overcategoryVertex n)) := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom h
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq hh
  let σ : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm cs.simplex
  have hσ0 : stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm n.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, cs.d₀]
    rfl
  have hσ1 : stdSimplex.δ 1 ≫ σ = SSet.yonedaEquiv.symm m.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, cs.d₁]
    rfl
  let J : simplicialJoin (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 1 0).hom ≫ σ
  have hJ : simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ J = SSet.const x := by
    dsimp only [J]
    rw [← Category.assoc, simplicialJoinStdIso_inr, stdSimplex_map_inr'_one_zero, Category.assoc,
      hσ0]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const, n.tgt_eq]
  let θ := (simplicialOvercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) Δ[1]).symm
    ⟨J, hJ⟩
  have hend (i : Fin 2) {c : C _⦋0⦌} (k : SSet.Edge c x)
      (hk : stdSimplex.δ i.castSucc ≫ σ = SSet.yonedaEquiv.symm k.edge) :
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).δ i (SSet.yonedaEquiv θ) =
        overcategoryVertex k := by
    apply (simplicialOvercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
      simplicialOvercategoryVertexEquiv_apply_val, ← stdSimplex.yonedaEquiv_δ_comp,
      Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    dsimp only [J]
    have key : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
          (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc := by
      rw [← Iso.inv_comp_eq, ← Category.assoc, ← δ_comp_simplicialJoinStdIso_one_zero_inv i,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hk, ← Category.assoc, key, Category.assoc]
  exact ⟨SSet.Edge.mk (SSet.yonedaEquiv θ) (hend 1 m hσ1) (hend 0 n hσ0)⟩

variable {K D : SSet.{u}} [D.Quasicategory]

private theorem factorization_aux {x y : D _⦋0⦌} (e : Edge x y) (he : IsTruncatedMorphism (-1) e)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))
    (hq : IsColimitDiagram (q ≫ simplicialOvercategoryProjection _))
    (h : ∀ k : K _⦋0⦌, ∃ g : HomotopyCategory.mk
      ((simplicialOvercategoryProjection _).app (op ⦋0⦌) ((colimitConeDiagram q).app _ k)) ⟶
        HomotopyCategory.mk x,
      g ≫ homMk e = homMk (overVertexEdgeStruct y ((colimitConeDiagram q).app _ k))) :
    ∃ g : HomotopyCategory.mk ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
        (colimitConeApex q)) ⟶ HomotopyCategory.mk x,
      g ≫ homMk e = homMk (overVertexEdgeStruct y (colimitConeApex q)) := by
  have := quasicategory_simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  have hq' := isColimitDiagram_of_isColimitDiagram_comp_projection _ q hq
  obtain ⟨g⟩ := (nonempty_rightMappingSpace_iff_nonempty_edge _ _).1
    (nonempty_rightMappingSpace_apex_of_isColimitDiagram hq'
      ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) e).1 he) fun k ↦ by
        obtain ⟨g, hg⟩ := h k
        obtain ⟨t⟩ := nonempty_edge_overcategoryVertex_of_factorization g hg
        exact (nonempty_rightMappingSpace_iff_nonempty_edge _ _).2
          ⟨t.ofEq (overcategoryVertex_overVertexEdgeStruct _ _) rfl⟩)
  exact exists_factorization_of_edge_overcategoryVertex
    (g.ofEq (overcategoryVertex_overVertexEdgeStruct _ _).symm rfl)

/-- **Factorization of a map out of a colimit.** Let `q` be a colimit cone in an ∞-category,
`σ : colim q ⟶ y` a morphism and `e : x ⟶ y` a monomorphism. If the restriction of `σ` to every
value of the diagram factors through `e` in the homotopy category, then so does `σ`. -/
theorem IsColimitDiagram.exists_factorization_of_isMonomorphism
    {q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D} (hq : IsColimitDiagram q) {x y : D _⦋0⦌}
    (e : Edge x y) (he : IsTruncatedMorphism (-1) e) (σ : Edge (colimitConeApex q) y)
    (h : ∀ k : K _⦋0⦌, ∃ g : HomotopyCategory.mk ((colimitConeDiagram q).app _ k) ⟶
      HomotopyCategory.mk x, g ≫ homMk e = homMk (colimitConeLeg q k) ≫ homMk σ) :
    ∃ g : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk x,
      g ≫ homMk e = homMk σ := by
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  have hπ := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))
  have sq : CommSq (SSet.const (overcategoryVertex σ)) (simplicialJoinInr K (Δ[0] : SSet.{u})) π
      q := by
    refine ⟨?_⟩
    rw [SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex]
    exact colimitConeApex_const q
  have : HasLiftingProperty (simplicialJoinInr K (Δ[0] : SSet.{u})) π :=
    rightAnodyneExtensions_simplicialJoinInr_point K _ hπ
  obtain ⟨q', hq', hσ⟩ : ∃ q', q' ≫ π = q ∧ colimitConeApex q' = overcategoryVertex σ :=
    ⟨sq.lift, sq.fac_right, (congrArg SSet.yonedaEquiv sq.fac_left).trans
      (SSet.yonedaEquiv_const _)⟩
  subst hq'
  have hσ' : homMk (overVertexEdgeStruct y (colimitConeApex q')) = homMk σ := by
    have key (v) (hv : v = overcategoryVertex σ) :
        (overVertexEdgeStruct y v).edge = σ.edge := by
      rw [hv, overVertexEdgeStruct_overcategoryVertex]
    exact congrArg homMk (Edge.ext (key _ hσ))
  obtain ⟨g, hg⟩ := factorization_aux e he q' hq fun k ↦ by
    obtain ⟨g, hg⟩ := h k
    refine ⟨g, hg.trans ?_⟩
    rw [← hσ']
    have hk : colimitConeLeg (q' ≫ π) k = (colimitConeLeg q' k).map π := by
      apply Edge.ext
      refine (colimitConeLeg_edge _ k).trans (Eq.trans ?_
        (congrArg (π.app (op ⦋1⦌)) (colimitConeLeg_edge q' k)).symm)
      rw [← SSet.yonedaEquiv_comp]
      simp only [Category.assoc]
    rw [hk]
    exact overEdge_comp_homMk y (colimitConeLeg q' k)
  exact ⟨g, hg.trans hσ'⟩

end

end HigherToposTheory
