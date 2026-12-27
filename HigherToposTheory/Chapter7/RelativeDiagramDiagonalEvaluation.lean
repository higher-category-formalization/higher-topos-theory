module

public import HigherToposTheory.Chapter7.CompactArrowCommaDegrees
public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
import LeanFormalizations.Quasicategories.CartesianFixedBaseTriangle
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-! The diagonal of the strict relative diagram cores evaluates in the original total
simplicial set. Its base coordinate is the original base coordinate of the bisimplex. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.BisimplicialDiagonal LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The strict standard-simplex diagram of the actual relative cores, with base forgotten. -/
abbrev relativeDiagramCoreSimplicialDiagram {E B : SSet.{u}} {q : E ⟶ B}
    (hq : IsCartesianFibration q) : BisimplicialDiagonal.Diagram.{u} :=
  SSet.stdSimplex.op ⋙ relativeDiagramCores hq ⋙ Over.forget B

/-- The actual map from the relative cores into the standard-simplex cotensors of the total. -/
def relativeDiagramCoreToCotensor {E B : SSet.{u}} {q : E ⟶ B}
    (hq : IsCartesianFibration q) : relativeDiagramCoreSimplicialDiagram hq ⟶ cotensorDiagram.obj E where
  app n := (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q (stdSimplex.obj n.unop))).ι ≫
    relativeDiagramForgetBase q (stdSimplex.obj n.unop)
  naturality {m n} a := by
    change relativeDiagramCoreRestrict hq (stdSimplex.map a.unop) ≫
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q (stdSimplex.obj n.unop))).ι ≫
        relativeDiagramForgetBase q (stdSimplex.obj n.unop) =
      (_ ≫ relativeDiagramForgetBase q (stdSimplex.obj m.unop)) ≫ (pre (stdSimplex.map a.unop)).app E
    have h : leftFibrationCotensorMap q (stdSimplex.map a.unop) ≫
        relativeDiagramForgetBase q (stdSimplex.obj n.unop) =
      relativeDiagramForgetBase q (stdSimplex.obj m.unop) ≫ (pre (stdSimplex.map a.unop)).app E :=
      leftFibrationCotensorMap_fst q (stdSimplex.map a.unop)
    rw [relativeDiagramCoreRestrict_ι_assoc, h, Category.assoc]

/-- Evaluating the square of each diagonal simplex on its own diagonal gives one map
into the total of the original Cartesian fibration. -/
def relativeDiagramCoreDiagonalEvaluation {E B : SSet.{u}} {q : E ⟶ B}
    (hq : IsCartesianFibration q) : diagonal.obj (relativeDiagramCoreSimplicialDiagram hq) ⟶ E :=
  diagonal.map (relativeDiagramCoreToCotensor hq) ≫ diagonalCounit E

set_option backward.isDefEq.respectTransparency false in
/-- Diagonal evaluation commutes with the original projection, in every degree. -/
theorem relativeDiagramCoreDiagonalEvaluation_comp_app {E B : SSet.{u}} {q : E ⟶ B}
    (hq : IsCartesianFibration q) (n : SimplexCategory)
    (x : (relativeDiagramCore q (stdSimplex.obj n)).obj (op n)) :
    (relativeDiagramCoreDiagonalEvaluation hq ≫ q).app (op n) x =
      (relativeDiagramCoreBase q (stdSimplex.obj n)).app (op n) x := by
  let K := stdSimplex.obj n
  let u := SSet.yonedaEquiv.symm x
  let g : K ⟶ (ihom K).obj E := u ≫ (relativeDiagramCoreToCotensor hq).app (op n)
  let b : K ⟶ B := u ≫ relativeDiagramCoreBase q K
  have h : g ≫ (ihom K).map q = b ≫ curry (snd K B) := by
    have hp : relativeDiagramForgetBase q K ≫ (ihom K).map q =
        leftFibrationCotensorProjection q K ≫ curry (snd K B) := pullback.condition
    dsimp only [g, b, relativeDiagramCoreToCotensor, relativeDiagramCoreBase]
    simp only [Category.assoc]
    exact congrArg (fun k ↦ u ≫
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q K)).ι ≫ k) hp
  have he : uncurry g ≫ q = snd K K ≫ b := by
    rw [← uncurry_natural_right, h, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
  let i := stdSimplex.objEquiv.symm (𝟙 n)
  let a : ((ihom K).obj E).obj (op n) := ((relativeDiagramCoreToCotensor hq).app (op n)).app (op n) x
  have hx : SSet.yonedaEquiv.symm a = g := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    dsimp only [g, u, a]
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hb : b.app (op n) i = (relativeDiagramCoreBase q K).app (op n) x := by
    change (SSet.yonedaEquiv b) = _
    dsimp only [b, u]
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change (uncurry (SSet.yonedaEquiv.symm a) ≫ q).app (op n) (i, i) = _
  rw [hx, he]
  exact hb

set_option backward.isDefEq.respectTransparency false in
/-- The original base simplex of each relative core, taken diagonally in both degrees. -/
def relativeDiagramCoreDiagonalProjection {E B : SSet.{u}} {q : E ⟶ B}
    (hq : IsCartesianFibration q) : diagonal.obj (relativeDiagramCoreSimplicialDiagram hq) ⟶ B where
  app n := (relativeDiagramCoreBase q (stdSimplex.obj n.unop)).app n
  naturality {m n} a := by
    apply ConcreteCategory.hom_ext
    intro x
    let r := relativeDiagramCoreRestrict hq (stdSimplex.map a.unop)
    let p := relativeDiagramCoreBase q (stdSimplex.obj n.unop)
    change p.app n ((relativeDiagramCore q (stdSimplex.obj n.unop)).map a (r.app m x)) =
      B.map a ((relativeDiagramCoreBase q (stdSimplex.obj m.unop)).app m x)
    rw [NatTrans.naturality_apply]
    exact congrArg (fun z ↦ B.map a (z.app m x)) (relativeDiagramCoreRestrict_base hq (stdSimplex.map a.unop))

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal evaluation maps the original relative cores over the original base. -/
theorem relativeDiagramCoreDiagonalEvaluation_comp {E B : SSet.{u}} {q : E ⟶ B}
    (hq : IsCartesianFibration q) :
    relativeDiagramCoreDiagonalEvaluation hq ≫ q = relativeDiagramCoreDiagonalProjection hq := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  exact relativeDiagramCoreDiagonalEvaluation_comp_app hq n.unop x

set_option backward.isDefEq.respectTransparency false in
private theorem exists_diagonalSimplex_of_grid {E B : SSet.{u}} {q : E ⟶ B}
    (hq : IsCartesianFibration q) {n : ℕ} {b : Δ[n] ⟶ B}
    (g : (Δ[n] : SSet.{u}) ⊗ Δ[n] ⟶ E) (hg : g ≫ q = snd _ _ ≫ b)
    (hc : ∀ (a : (Δ[1] : SSet.{u}) ⟶ Δ[n]) (k : (Δ[n] : SSet.{u}) _⦋0⦌),
      IsCartesianEdge q (lift (SSet.const k) a ≫ g)) :
    ∃ x : (relativeDiagramCore q (Δ[n] : SSet.{u})) _⦋n⦌,
      (relativeDiagramCoreDiagonalEvaluation hq).app (op ⦋n⦌) x =
        SSet.yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ g) := by
  let K : SSet.{u} := Δ[n]
  have hp : curry g ≫ (ihom K).map q = b ≫ curry (snd K B) := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry,
      whiskerLeft_snd]
    exact hg
  let l : K ⟶ leftFibrationCotensor q K := pullback.lift (curry g) b hp
  have hl : l ≫ relativeDiagramForgetBase q K = curry g := pullback.lift_fst _ _ _
  let a := SSet.yonedaEquiv l
  have ha : a ∈ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q K)).obj (op ⦋n⦌) := by
    apply (mem_cartesianEdgeSubcomplex_iff a).2
    intro e
    rw [Equiv.symm_apply_apply]
    apply (isCartesianEdge_relativeDiagrams_iff hq K _).2
    intro k
    rw [Category.assoc, reassoc_of% hl, comp_evalAtVertex, uncurry_curry]
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
    exact hc e k
  let x : (relativeDiagramCore q K) _⦋n⦌ := ⟨a, ha⟩
  refine ⟨x, ?_⟩
  let y : ((ihom K).obj E).obj (op ⦋n⦌) :=
    ((relativeDiagramCoreToCotensor hq).app (op ⦋n⦌)).app (op ⦋n⦌) x
  have hy : SSet.yonedaEquiv.symm y = curry g := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← hl, SSet.yonedaEquiv_comp]
    rfl
  let i := stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)
  change (uncurry (SSet.yonedaEquiv.symm y)).app (op ⦋n⦌) (i, i) = _
  rw [hy, uncurry_curry]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An edge over a constant base vertex is recovered by varying the diagram coordinate of
the grid, with constant Cartesian edges in the base coordinate. -/
theorem exists_diagonalEdge_of_verticalEdge {E B : SSet.{u}} {q : E ⟶ B}
    (hq : IsCartesianFibration q) (e : Δ[1] ⟶ E) {b : B _⦋0⦌}
    (he : e ≫ q = SSet.const b) :
    ∃ x : (relativeDiagramCore q (Δ[1] : SSet.{u})) _⦋1⦌,
      (relativeDiagramCoreDiagonalEvaluation hq).app (op ⦋1⦌) x = SSet.yonedaEquiv e := by
  let K : SSet.{u} := Δ[1]
  obtain ⟨x, hx⟩ := exists_diagonalSimplex_of_grid hq (b := SSet.const b) (fst K K ≫ e)
    (by rw [Category.assoc, he, SSet.comp_const, SSet.comp_const]) (by
      intro a k
      rw [lift_fst_assoc, SSet.const_comp]
      exact hq.isCartesianEdge_const _)
  exact ⟨x, hx⟩

set_option backward.isDefEq.respectTransparency false in
/-- A Cartesian edge is recovered by varying the base coordinate of the grid, with constant
diagrams along the diagram coordinate. -/
theorem exists_diagonalEdge_of_cartesianEdge {E B : SSet.{u}} {q : E ⟶ B}
    (hq : IsCartesianFibration q) (e : Δ[1] ⟶ E) (he : IsCartesianEdge q e) :
    ∃ x : (relativeDiagramCore q (Δ[1] : SSet.{u})) _⦋1⦌,
      (relativeDiagramCoreDiagonalEvaluation hq).app (op ⦋1⦌) x = SSet.yonedaEquiv e := by
  let K : SSet.{u} := Δ[1]
  obtain ⟨x, hx⟩ := exists_diagonalSimplex_of_grid hq (b := e ≫ q) (snd K K ≫ e)
    (Category.assoc _ _ _) (by
      intro a k
      rw [lift_snd_assoc]
      rcases stdSimplex_one_edge_cases a with ha | rfl
      · exact hq.isCartesianEdge_comp_of_apply_eq a ha e
      · simpa only [Category.id_comp] using he)
  exact ⟨x, hx⟩

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal evaluation identifies the vertices with the original total vertices. -/
theorem bijective_relativeDiagramCoreDiagonalEvaluation_vertices
    {E B : SSet.{u}} {q : E ⟶ B} (hq : IsCartesianFibration q) :
    Function.Bijective ((relativeDiagramCoreDiagonalEvaluation hq).app (op ⦋0⦌)) := by
  let K : SSet.{u} := Δ[0]
  constructor
  · intro x y hxy
    let diag : K ⟶ K ⊗ K := lift (𝟙 K) (𝟙 K)
    have hd : snd K K ≫ diag = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [diag]
    let cot (z : (relativeDiagramCore q K) _⦋0⦌) : ((ihom K).obj E) _⦋0⦌ :=
      ((relativeDiagramCoreToCotensor hq).app (op ⦋0⦌)).app (op ⦋0⦌) z
    change SSet.yonedaEquiv (diag ≫ uncurry (SSet.yonedaEquiv.symm (cot x))) =
      SSet.yonedaEquiv (diag ≫ uncurry (SSet.yonedaEquiv.symm (cot y))) at hxy
    have hcot : cot x = cot y := by
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective
      simpa only [← Category.assoc, hd, Category.id_comp] using
        congrArg (snd K K ≫ ·) (SSet.yonedaEquiv.injective hxy)
    have hb : (relativeDiagramCoreBase q K).app (op ⦋0⦌) x =
        (relativeDiagramCoreBase q K).app (op ⦋0⦌) y := by
      rw [← relativeDiagramCoreDiagonalEvaluation_comp_app hq ⦋0⦌ x,
        ← relativeDiagramCoreDiagonalEvaluation_comp_app hq ⦋0⦌ y]
      exact congrArg (q.app (op ⦋0⦌)) hxy
    apply Subtype.ext
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hcot
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hb
  · intro z
    obtain ⟨x, hx⟩ := exists_diagonalSimplex_of_grid hq
      (b := SSet.const (q.app (op ⦋0⦌) z)) (snd K K ≫ SSet.const z) (by
        rw [Category.assoc, SSet.const_comp]) (by
        intro a k
        rw [lift_snd_assoc, SSet.comp_const]
        exact hq.isCartesianEdge_const z)
    exact ⟨x, hx.trans (SSet.yonedaEquiv_const z)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every total edge is the long edge of its Cartesian factorization triangle, whose
vertical and Cartesian short edges form a horn in the diagonal. The triangle lies over
the source degeneracy of the original base edge. -/
theorem exists_diagonalHorn_cartesianFactorization {E B : SSet.{u}} {q : E ⟶ B}
    (hq : IsCartesianFibration q) (e : (Δ[1] : SSet.{u}) ⟶ E) :
    ∃ (a : (Λ[2, 1] : SSet.{u}) ⟶ diagonal.obj (relativeDiagramCoreSimplicialDiagram hq))
      (t : (Δ[2] : SSet.{u}) ⟶ E),
      (horn 2 1).ι ≫ t = a ≫ relativeDiagramCoreDiagonalEvaluation hq ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = e ∧
      t ≫ q = stdSimplex.σ (0 : Fin 2) ≫ e ≫ q ∧
      IsCartesianEdge q (stdSimplex.δ (0 : Fin 3) ≫ t) := by
  obtain ⟨c, t, hc, ht₀, ht₁, hbase⟩ :=
    cartesianFibrations_factors_edge q ((isCartesianFibration_iff_shared q).1 hq) e
  rw [← isCartesianEdge_iff_shared] at hc
  let v := stdSimplex.δ (2 : Fin 3) ≫ t
  have hdeg :
      stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
    decide
  have hv : v ≫ q = SSet.const ((e ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [Category.assoc, hbase, ← Category.assoc, hdeg, Category.assoc,
      stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.comp_const]
  obtain ⟨x, hx⟩ := exists_diagonalEdge_of_verticalEdge hq v hv
  obtain ⟨y, hy⟩ := exists_diagonalEdge_of_cartesianEdge hq c hc
  let D := diagonal.obj (relativeDiagramCoreSimplicialDiagram hq)
  let f := relativeDiagramCoreDiagonalEvaluation hq
  let x' : D _⦋1⦌ := x
  let y' : D _⦋1⦌ := y
  let l : Δ[1] ⟶ D := SSet.yonedaEquiv.symm x'
  let r : Δ[1] ⟶ D := SSet.yonedaEquiv.symm y'
  have hl : l ≫ f = v := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv l = x' from Equiv.apply_symm_apply _ _]
    exact hx
  have hr : r ≫ f = c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv r = y' from Equiv.apply_symm_apply _ _]
    exact hy
  have hmeet : stdSimplex.δ (0 : Fin 2) ≫ l = stdSimplex.δ (1 : Fin 2) ≫ r := by
    apply SSet.yonedaEquiv.injective
    apply (bijective_relativeDiagramCoreDiagonalEvaluation_vertices hq).1
    change f.app _ _ = f.app _ _
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc,
      Category.assoc, hl, hr, ← ht₀]
    exact congrArg SSet.yonedaEquiv (by
      dsimp only [v]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      decide)
  let H := horn₂₁.isPushout.{u}
  let a := H.desc l r hmeet
  refine ⟨a, t, ?_, ht₁, hbase, ht₀ ▸ hc⟩
  apply H.hom_ext
  · rw [← Category.assoc, ← Category.assoc, H.inl_desc, horn.ι_ι, hl]
  · rw [← Category.assoc, ← Category.assoc, H.inr_desc, horn.ι_ι, hr, ht₀]

end
end HigherToposTheory
