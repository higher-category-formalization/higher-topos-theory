module

public import HigherToposTheory.Chapter7.CompactArrowCommaDegrees
public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import all HigherToposTheory.Chapter3.LeftFibrationCotensor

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

end
end HigherToposTheory
