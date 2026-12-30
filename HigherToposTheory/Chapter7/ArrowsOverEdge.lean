module

public import HigherToposTheory.Chapter7.PullbackSquareFibres
import all HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Morphisms over an edge, and pullbacks relative to the base

Let `C` be an ∞-category and `e : z₀ ⟶ z₁` a morphism of `C`. The arrows of `C` over `e` form the
∞-category `M = ArrowsOver e = Fun(Δ¹, C) ×_C Δ¹` over `Δ¹`
([HTT §6.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=549), printed p. 531). The slices
`C_{/z₀}` and `C_{/z₁}` map to its fibres over `0` and `1`. A morphism of `M` from `f : a ⟶ z₀` to
`g : b ⟶ z₁` is a square whose bottom side is `e`, and a homotopy of such morphisms does not move
`e`. So the homotopy category of `M` keeps more information than the homotopy category of `C`, where
a homotopy may move the bottom side along a loop.

## Main results

- `ArrowsOver.bijective_comp`: composition with a Cartesian morphism `v ⟶ w` of `M` is bijective on
  morphisms `u ⟶ v` over `0` in the homotopy category of `M`.
- `SlicePullback.overEdge`: the projection `z₀ ×_{z₁} v ⟶ v` as a Cartesian morphism of `M`, natural
  in `v` by `SlicePullback.homMk_overEdge_naturality`.
- `SlicePullback.existsUnique_comp_overEdge`: a morphism `f ⟶ v` over `e` factors uniquely through
  this projection. This is the universal property of the pullback relative to `z₀`.
- `IsSquareWithSides.overEdge`: a square with bottom side `e` as a morphism of `M`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.SliceClassification (exists_homMk_eq)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Uniqueness of lifts along a Cartesian edge -/

private theorem lastOuterHornFinalEdge_one_eq :
    LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 1 =
      stdSimplex.δ (0 : Fin 3) ≫ horn.ι (3 : Fin 4) 0 (by decide) := by
  apply (cancel_mono (horn 3 (3 : Fin 4)).ι).1
  refine (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion 1).trans ?_
  rw [Category.assoc, horn.ι_ι]
  change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
    stdSimplex.map (SimplexCategory.δ (0 : Fin 4))
  rw [← Functor.map_comp]
  apply congrArg stdSimplex.map
  ext i : 3
  fin_cases i <;> decide

/-- Let `g` be a `p`-Cartesian edge. Two 2-simplices with last edge `g`, the same long edge and the
same image under `p` have homotopic first edges. -/
theorem homMk_eq_of_isCartesianEdge {E S : SSet.{u}} (p : E ⟶ S) {w v v' : E _⦋0⦌}
    {φ ψ : Edge w v} {g : Edge v v'} {h : Edge w v'}
    (hg : IsCartesianEdge p (SSet.yonedaEquiv.symm g.edge)) (s : Edge.CompStruct φ g h)
    (t : Edge.CompStruct ψ g h) (hst : p.app (op ⦋2⦌) s.simplex = p.app (op ⦋2⦌) t.simplex) :
    homMk φ = homMk ψ := by
  let σ : (Δ[2] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm s.simplex
  let τ : (Δ[2] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm t.simplex
  let η : (Δ[2] : SSet.{u}) ⟶ E := stdSimplex.σ 0 ≫ SSet.yonedaEquiv.symm h.edge
  have hσ₀ : stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm g.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀]
  have hσ₁ : stdSimplex.δ 1 ≫ σ = SSet.yonedaEquiv.symm h.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁]
  have hτ₀ : stdSimplex.δ 0 ≫ τ = SSet.yonedaEquiv.symm g.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
  have hτ₁ : stdSimplex.δ 1 ≫ τ = SSet.yonedaEquiv.symm h.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]
  have hη₀ : stdSimplex.δ 0 ≫ η = SSet.yonedaEquiv.symm h.edge := by
    rw [← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp]
  have hη₁ : stdSimplex.δ 1 ≫ η = SSet.yonedaEquiv.symm h.edge := by
    rw [← Category.assoc, stdSimplex_δ_one_comp_σ_zero, Category.id_comp]
  have hbase : σ ≫ p = τ ≫ p := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hst]
  let F (j : Fin 4) (_ : j ≠ 3) : (Δ[2] : SSet.{u}) ⟶ E :=
    if j = 0 then τ else if j = 1 then σ else η
  have hF : horn.IsCompatible (i := (3 : Fin 4)) F := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      try first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact absurd hij (by decide)
    · exact hτ₀.trans hσ₀.symm
    · exact hτ₁.trans hη₀.symm
    · exact hσ₁.trans hη₁.symm
  have hd (j : Fin 4) (hj : j ≠ 3) : horn.ι 3 j hj ≫ hF.desc = F j hj := hF.ι_desc j hj
  have hσδ : σ = stdSimplex.δ (1 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) ≫ σ := by
    rw [← Category.assoc, show stdSimplex.δ.{u} (1 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) = 𝟙 _ from
      CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl, Category.id_comp]
  have hτδ : τ = stdSimplex.δ (0 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) ≫ τ := by
    rw [← Category.assoc, show stdSimplex.δ.{u} (0 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) = 𝟙 _ from
      CosimplicialObject.δ_comp_σ_self' stdSimplex rfl, Category.id_comp]
  have hηδ : η = stdSimplex.δ (2 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) ≫ σ := by
    rw [← Category.assoc, show stdSimplex.δ.{u} (2 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) =
      stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
        CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide),
      Category.assoc, hσ₁]
  have sq : CommSq hF.desc (horn 3 (3 : Fin 4)).ι p (stdSimplex.σ (0 : Fin 3) ≫ σ ≫ p) := ⟨by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [← Category.assoc, hd, ← Category.assoc, horn.ι_ι]
    fin_cases j
    · exact (congrArg (· ≫ p) hτδ).trans (by simp only [Category.assoc, hbase]; rfl)
    · exact (congrArg (· ≫ p) hσδ).trans (by simp only [Category.assoc]; rfl)
    · exact (congrArg (· ≫ p) hηδ).trans (by simp only [Category.assoc]; rfl)
    · exact absurd rfl hj⟩
  obtain ⟨L, hL⟩ : ∃ L : (Δ[3] : SSet.{u}) ⟶ E, (horn 3 (3 : Fin 4)).ι ≫ L = hF.desc := by
    obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p _).1 hg 1 sq (by
      rw [lastOuterHornFinalEdge_one_eq, Category.assoc, hd]
      exact hτ₀)).exists_lift
    exact ⟨l.l, l.fac_left⟩
  let θ : (Δ[2] : SSet.{u}) ⟶ E := stdSimplex.δ (3 : Fin 4) ≫ L
  have hl (j : Fin 4) (hj : j ≠ 3) : stdSimplex.δ j ≫ L = F j hj := by
    rw [← horn.ι_ι (3 : Fin 4) j hj, Category.assoc, hL, hd]
  have hδ {i : Fin 3} {j : Fin 3} (hij : i ≤ j) (hj : i.castSucc ≠ 3) :
      stdSimplex.δ i ≫ stdSimplex.δ j.succ ≫ L = stdSimplex.δ j ≫ F i.castSucc hj := by
    rw [← hl _ hj, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ L) (CosimplicialObject.δ_comp_δ stdSimplex hij)
  have hθ₀ : stdSimplex.δ 0 ≫ θ = SSet.yonedaEquiv.symm ψ.edge :=
    (hδ (i := 0) (j := 2) (by decide) (by decide)).trans (by
      change stdSimplex.δ 2 ≫ τ = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂])
  have hθ₁ : stdSimplex.δ 1 ≫ θ = SSet.yonedaEquiv.symm φ.edge :=
    (hδ (i := 1) (j := 2) (by decide) (by decide)).trans (by
      change stdSimplex.δ 2 ≫ σ = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂])
  have hθ₂ : stdSimplex.δ 2 ≫ θ = SSet.yonedaEquiv.symm (Edge.id w).edge :=
    (hδ (i := 2) (j := 2) (by decide) (by decide)).trans (by
      change stdSimplex.δ 2 ≫ stdSimplex.σ 0 ≫ _ = _
      rw [← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc,
        h.δ_one_yonedaEquiv_symm]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]
      rfl)
  let c : Edge.CompStruct (Edge.id w) ψ φ := Edge.CompStruct.mk (SSet.yonedaEquiv θ)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hθ₂, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hθ₀, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hθ₁, Equiv.apply_symm_apply])
  have := HomotopyCategory.homMk_comp_homMk c
  rwa [HomotopyCategory.homMk_id, Category.id_comp, eq_comm] at this

/-- Simplices of `Δ¹` are determined by their vertices. -/
private theorem stdSimplexOne_ext {s t : (Δ[1] : SSet.{u}) _⦋2⦌}
    (h₀ : (Δ[1] : SSet.{u}).δ 0 s = (Δ[1] : SSet.{u}).δ 0 t)
    (h₁ : (Δ[1] : SSet.{u}).δ 1 s = (Δ[1] : SSet.{u}).δ 1 t) : s = t := by
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  · exact congrArg (fun r : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ SSet.stdSimplex.asOrderHom r 0) h₁
  · exact congrArg (fun r : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ SSet.stdSimplex.asOrderHom r 0) h₀
  · exact congrArg (fun r : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ SSet.stdSimplex.asOrderHom r 1) h₀

/-- **Cartesian edges over the interval.** Let `p : E ⟶ Δ¹` be a map from an ∞-category and let
`g : v ⟶ v'` be a `p`-Cartesian edge. For every `w` in the fibre of `v`, composition with `g` is a
bijection from morphisms `w ⟶ v` to morphisms `w ⟶ v'` in the homotopy category. -/
theorem bijective_comp_homMk_of_isCartesianEdge {E : SSet.{u}} [E.Quasicategory]
    (p : E ⟶ Δ[1]) {w v v' : E _⦋0⦌} (g : Edge v v')
    (hg : IsCartesianEdge p (SSet.yonedaEquiv.symm g.edge))
    (hw : p.app (op ⦋0⦌) w = p.app (op ⦋0⦌) v) :
    Function.Bijective fun φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk v ↦ φ ≫ homMk g := by
  have ext₁ {a b : (Δ[1] : SSet.{u}) _⦋1⦌} (h₀ : (Δ[1] : SSet.{u}).δ 0 a = (Δ[1] : SSet.{u}).δ 0 b)
      (h₁ : (Δ[1] : SSet.{u}).δ 1 a = (Δ[1] : SSet.{u}).δ 1 b) : a = b := by
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    · exact congrArg (fun r : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ SSet.stdSimplex.asOrderHom r 0) h₁
    · exact congrArg (fun r : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ SSet.stdSimplex.asOrderHom r 0) h₀
  constructor
  · intro φ ψ h
    obtain ⟨f, rfl⟩ := exists_homMk_eq φ
    obtain ⟨f', rfl⟩ := exists_homMk_eq ψ
    obtain ⟨k, hk⟩ := exists_homMk_eq (homMk f ≫ homMk g)
    obtain ⟨s⟩ := compStruct_of_homMk_comp_eq hk.symm
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq (h.symm.trans hk.symm)
    refine homMk_eq_of_isCartesianEdge p hg s t (stdSimplexOne_ext ?_ ?_)
    · exact (SSet.δ_naturality_apply p 0 _).symm.trans ((congrArg _ (s.d₀.trans t.d₀.symm)).trans
        (SSet.δ_naturality_apply p 0 _))
    · exact (SSet.δ_naturality_apply p 1 _).symm.trans ((congrArg _ (s.d₁.trans t.d₁.symm)).trans
        (SSet.δ_naturality_apply p 1 _))
  · intro ψ
    obtain ⟨k, rfl⟩ := exists_homMk_eq ψ
    have hkg : p.app (op ⦋1⦌) k.edge = p.app (op ⦋1⦌) g.edge := ext₁
      ((SSet.δ_naturality_apply p 0 _).symm.trans ((congrArg _ (k.tgt_eq.trans g.tgt_eq.symm)).trans
        (SSet.δ_naturality_apply p 0 _)))
      ((SSet.δ_naturality_apply p 1 _).symm.trans (((congrArg _ k.src_eq).trans hw).trans
        ((congrArg _ g.src_eq.symm).trans (SSet.δ_naturality_apply p 1 _))))
    obtain ⟨t, ht₀, ht₁, -⟩ := exists_triangle_of_isCartesianEdge p hg
      (e := SSet.yonedaEquiv.symm k.edge)
      (by rw [g.δ_zero_yonedaEquiv_symm, k.δ_zero_yonedaEquiv_symm])
      (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hkg])
    let D : Edge w v := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
        Category.assoc, ht₁, k.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
        Category.assoc, ht₀, g.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    refine ⟨homMk D, HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv t) ?_ ?_ ?_)⟩
    · exact (stdSimplex.yonedaEquiv_δ_comp _ _).symm
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ht₀, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ht₁, Equiv.apply_symm_apply]

/-! ### Arrows over an edge -/

section ArrowsOver

variable {C : SSet.{u}} {z₀ z₁ : C _⦋0⦌} (e : Edge z₀ z₁)

/-- The arrows of `C` over the edge `e : z₀ ⟶ z₁`: the simplicial set `Fun(Δ¹, C) ×_C Δ¹`, where
`Fun(Δ¹, C) ⟶ C` is evaluation at the target. -/
abbrev ArrowsOver : SSet.{u} :=
  pullback (arrowEndpoint C 1) (SSet.yonedaEquiv.symm e.edge)

namespace ArrowsOver

/-- The projection of the arrows over `e` to the interval. -/
abbrev toInterval : ArrowsOver e ⟶ Δ[1] :=
  pullback.snd (arrowEndpoint C 1) (SSet.yonedaEquiv.symm e.edge)

/-- The underlying arrow of an arrow over `e`. -/
abbrev toArrow : ArrowsOver e ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  pullback.fst (arrowEndpoint C 1) (SSet.yonedaEquiv.symm e.edge)

instance [C.Quasicategory] : (ArrowsOver e).Quasicategory := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  exact quasicategory_of_innerFibration_stdSimplex (toInterval e)

private theorem overcategoryArrow_target {z : C _⦋0⦌} :
    overcategoryArrow (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) ≫ arrowEndpoint C 1 =
      SSet.const z := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]

/-- The slice over the source `z₀` of `e`, as the arrows over `e` in the fibre over `0`. -/
def ofSource : simplicialOvercategory (SSet.const z₀ : (Δ[0] : SSet.{u}) ⟶ C) ⟶ ArrowsOver e :=
  pullback.lift (overcategoryArrow (SSet.const z₀)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by
    rw [overcategoryArrow_target, SSet.const_comp, SlicePullback.edge_app_zero])

/-- The slice over the target `z₁` of `e`, as the arrows over `e` in the fibre over `1`. -/
def ofTarget : simplicialOvercategory (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ C) ⟶ ArrowsOver e :=
  pullback.lift (overcategoryArrow (SSet.const z₁)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (by
    rw [overcategoryArrow_target, SSet.const_comp, SlicePullback.edge_app_one])

/-- The source `a` of an arrow `a ⟶ z` over `e`. -/
abbrev source : ArrowsOver e ⟶ C := toArrow e ≫ arrowEndpoint C 0

theorem ofSource_toArrow : ofSource e ≫ toArrow e = overcategoryArrow (SSet.const z₀) :=
  pullback.lift_fst _ _ _

theorem ofTarget_toArrow : ofTarget e ≫ toArrow e = overcategoryArrow (SSet.const z₁) :=
  pullback.lift_fst _ _ _

theorem ofSource_source : ofSource e ≫ source e = simplicialOvercategoryProjection _ := by
  rw [ofSource, source, pullback.lift_fst_assoc, overcategoryArrow_source]

theorem ofTarget_source : ofTarget e ≫ source e = simplicialOvercategoryProjection _ := by
  rw [ofTarget, source, pullback.lift_fst_assoc, overcategoryArrow_source]

theorem ofSource_toInterval :
    ofSource e ≫ toInterval e = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
  pullback.lift_snd _ _ _

theorem ofTarget_toInterval :
    ofTarget e ≫ toInterval e = SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
  pullback.lift_snd _ _ _

/-- Two arrows over `e` are equal if their underlying edges and their images in the interval are. -/
private theorem vertex_ext {v w : (ArrowsOver e) _⦋0⦌}
    (h : (arrowVertexEdge ((toArrow e).app (op ⦋0⦌) v)).edge =
      (arrowVertexEdge ((toArrow e).app (op ⦋0⦌) w)).edge)
    (h' : (toInterval e).app (op ⦋0⦌) v = (toInterval e).app (op ⦋0⦌) w) : v = w := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, arrowVertex_ext h]
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h']

variable {e}

/-- **Lifts along a Cartesian morphism.** Let `g : v ⟶ w` be a Cartesian morphism of arrows over `e`
and let `u` be in the same fibre as `v`. Every morphism `u ⟶ w` in the homotopy category factors
uniquely through `g`. -/
theorem bijective_comp [C.Quasicategory] {u v w : (ArrowsOver e) _⦋0⦌} (g : Edge v w)
    (hg : IsCartesianEdge (toInterval e) (SSet.yonedaEquiv.symm g.edge))
    (hu : (toInterval e).app (op ⦋0⦌) u = (toInterval e).app (op ⦋0⦌) v) :
    Function.Bijective fun φ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v ↦ φ ≫ homMk g :=
  bijective_comp_homMk_of_isCartesianEdge (toInterval e) g hg hu

end ArrowsOver

/-- The fibre over `0`: all its objects have the same image in the interval. -/
theorem ArrowsOver.ofSource_app_toInterval
    (u v : (simplicialOvercategory (SSet.const z₀ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (ArrowsOver.toInterval e).app (op ⦋0⦌) ((ArrowsOver.ofSource e).app (op ⦋0⦌) u) =
      (ArrowsOver.toInterval e).app (op ⦋0⦌) ((ArrowsOver.ofSource e).app (op ⦋0⦌) v) := by
  have h (w) : (ArrowsOver.toInterval e).app (op ⦋0⦌) ((ArrowsOver.ofSource e).app (op ⦋0⦌) w) =
      stdSimplex.obj₀Equiv.symm 0 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_toInterval e) (op ⦋0⦌)) w
  rw [h, h]

/-! ### Squares over an edge -/

section Square

variable {e} {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌} {f : Edge a z₀} {h : Edge a b}
  {g : Edge b z₁}

theorem IsSquareWithSides.curry_arrowEndpoint_one (hs : IsSquareWithSides s f h e g) :
    curry s ≫ arrowEndpoint C 1 = 𝟙 _ ≫ SSet.yonedaEquiv.symm e.edge := by
  rw [Category.id_comp, LeanFormalizations.Quasicategories.curry_arrowEndpoint, hs.bottom]
  rfl

private theorem IsSquareWithSides.curry_endpoints (hs : IsSquareWithSides s f h e g) :
    stdSimplex.δ 1 ≫ curry s = SSet.yonedaEquiv.symm
        ((overcategoryArrow (SSet.const z₀)).app (op ⦋0⦌) (overcategoryVertex f)) ∧
      stdSimplex.δ 0 ≫ curry s = SSet.yonedaEquiv.symm
        ((overcategoryArrow (SSet.const z₁)).app (op ⦋0⦌) (overcategoryVertex g)) := by
  have key {a z : C _⦋0⦌} (f : Edge a z) {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
      (hv : f.edge = (arrowVertexEdge v).edge) :
      v = (overcategoryArrow (SSet.const z)).app (op ⦋0⦌) (overcategoryVertex f) :=
    arrowVertex_ext (hv.symm.trans ((arrowVertexEdge_overcategoryArrow _).trans
      (overVertexEdgeStruct_overcategoryVertex f)).symm)
  obtain ⟨v, w, F, hF, h₁, -, -, h₄⟩ := exists_edge_of_square hs.left hs.top hs.bottom hs.right
  rw [← key f h₁, ← key g h₄, ← hF, F.δ_one_yonedaEquiv_symm, F.δ_zero_yonedaEquiv_symm]
  exact ⟨rfl, rfl⟩

/-- A square with left side `f : a ⟶ z₀`, bottom side `e : z₀ ⟶ z₁` and right side `g : b ⟶ z₁`, as
a morphism from `f` to `g` over `e`. -/
def IsSquareWithSides.overEdge (hs : IsSquareWithSides s f h e g) :
    Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) (overcategoryVertex f))
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌) (overcategoryVertex g)) :=
  Edge.mk (SSet.yonedaEquiv (pullback.lift (curry s) (𝟙 _) hs.curry_arrowEndpoint_one))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hs.curry_endpoints.1, SSet.yonedaEquiv_symm_comp,
          ← NatTrans.comp_app_apply, ArrowsOver.ofSource, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, SSet.yonedaEquiv_symm_comp,
          ← NatTrans.comp_app_apply, ArrowsOver.ofSource_toInterval, Category.comp_id,
          stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_symm_zero]
        rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hs.curry_endpoints.2, SSet.yonedaEquiv_symm_comp,
          ← NatTrans.comp_app_apply, ArrowsOver.ofTarget, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, SSet.yonedaEquiv_symm_comp,
          ← NatTrans.comp_app_apply, ArrowsOver.ofTarget_toInterval, Category.comp_id,
          stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_symm_zero]
        rfl)

theorem IsSquareWithSides.yonedaEquiv_symm_overEdge (hs : IsSquareWithSides s f h e g) :
    SSet.yonedaEquiv.symm hs.overEdge.edge =
      pullback.lift (curry s) (𝟙 _) hs.curry_arrowEndpoint_one :=
  Equiv.symm_apply_apply _ _

/-- The source of the morphism given by a square is the top side of the square. -/
theorem IsSquareWithSides.overEdge_map_source (hs : IsSquareWithSides s f h e g) :
    (hs.overEdge.map (ArrowsOver.source e)).edge = h.edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [hs.top]
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hs.yonedaEquiv_symm_overEdge,
    ArrowsOver.source, pullback.lift_fst_assoc,
    LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  rfl

/-- The morphism given by a pullback square is Cartesian. -/
theorem IsSquareWithSides.isCartesianEdge_overEdge [C.Quasicategory]
    (hs : IsSquareWithSides s f h e g) (h' : IsPullbackSquare s) :
    IsCartesianEdge (ArrowsOver.toInterval e) (SSet.yonedaEquiv.symm hs.overEdge.edge) := by
  refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
  rw [hs.yonedaEquiv_symm_overEdge, pullback.lift_fst,
    isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
  exact h'

end Square

/-! ### Pullbacks relative to the base -/

namespace SlicePullback

variable {e} (P : SlicePullback (SSet.const z₀) (SSet.const z₁) (SSet.yonedaEquiv.symm e.edge))

/-- The squares of a pullback functor along `e`, as a natural transformation of functors to the
arrows over `e`. -/
def overMap : simplicialOvercategory (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ C) ⊗ Δ[1] ⟶
    ArrowsOver e :=
  pullback.lift P.square (snd _ _) P.square_target

theorem ι₀_overMap : SSet.ι₀ ≫ P.overMap = P.functor ≫ ArrowsOver.ofSource e := by
  apply pullback.hom_ext
  · rw [overMap, Category.assoc, pullback.lift_fst, P.square_zero, Category.assoc,
      ArrowsOver.ofSource, pullback.lift_fst]
  · rw [overMap, Category.assoc, pullback.lift_snd, Category.assoc, ArrowsOver.ofSource,
      pullback.lift_snd, SSet.ι₀_snd, SSet.comp_const]

theorem ι₁_overMap : SSet.ι₁ ≫ P.overMap = ArrowsOver.ofTarget e := by
  apply pullback.hom_ext
  · rw [overMap, Category.assoc, pullback.lift_fst, P.square_one,
      ArrowsOver.ofTarget, pullback.lift_fst]
  · rw [overMap, Category.assoc, pullback.lift_snd, ArrowsOver.ofTarget,
      pullback.lift_snd, SSet.ι₁_snd]

/-- The projection `z₀ ×_{z₁} v ⟶ v`, as a morphism of arrows over `e`. -/
def overEdge (v : (simplicialOvercategory (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) v))
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌) v) :=
  Edge.mk (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge v ≫ P.overMap)) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_intervalEdge, Category.assoc,
      ι₀_overMap, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_intervalEdge, Category.assoc,
      ι₁_overMap, SSet.const_comp, SSet.yonedaEquiv_const])

theorem yonedaEquiv_symm_overEdge
    (v : (simplicialOvercategory (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    SSet.yonedaEquiv.symm (P.overEdge v).edge =
      IntervalCorrespondence.intervalEdge v ≫ P.overMap :=
  Equiv.symm_apply_apply _ _

/-- The source of the projection `z₀ ×_{z₁} v ⟶ v` over `e` is the projection in `C`. -/
theorem overEdge_map_source
    (v : (simplicialOvercategory (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    ((P.overEdge v).map (ArrowsOver.source e)).edge = (P.edge v).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_overEdge,
    yonedaEquiv_symm_edge, Category.assoc, overMap, ArrowsOver.source,
    pullback.lift_fst_assoc, projection]

/-- The projection `z₀ ×_{z₁} v ⟶ v` is a Cartesian morphism of arrows over `e`. -/
theorem isCartesianEdge_overEdge
    (v : (simplicialOvercategory (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    IsCartesianEdge (ArrowsOver.toInterval e) (SSet.yonedaEquiv.symm (P.overEdge v).edge) := by
  refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
  rw [yonedaEquiv_symm_overEdge, Category.assoc, overMap, pullback.lift_fst]
  exact P.isCartesianEdge_square v

/-- The projections `z₀ ×_{z₁} v ⟶ v` are natural in the homotopy category of arrows over `e`. -/
theorem homMk_overEdge_naturality
    {v w : (simplicialOvercategory (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} (σ : Edge v w) :
    homMk (P.overEdge v) ≫ homMk (σ.map (ArrowsOver.ofTarget e)) =
      homMk ((σ.map P.functor).map (ArrowsOver.ofSource e)) ≫ homMk (P.overEdge w) := by
  let σ' : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ C) :=
    SSet.yonedaEquiv.symm σ.edge
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ArrowsOver e := lift (snd _ _ ≫ σ') (fst _ _) ≫ P.overMap
  have hfst (i : Fin 2) :
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s =
        IntervalCorrespondence.intervalEdge (σ'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) ≫
          P.overMap := by
    rw [← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, SSet.const_comp]
  refine homMk_comp_eq_of_square (s := s) ?_ ?_ ?_ ?_
  · rw [hfst, yonedaEquiv_symm_overEdge, edge_app_zero]
  · refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (SSet.yonedaEquiv_symm_comp _ _).symm).trans ?_
    rw [Category.assoc, ← ι₀_overMap, ← Category.assoc, ← Category.assoc]
    congr 1
  · refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans ?_
    rw [← ι₁_overMap, ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [hfst, yonedaEquiv_symm_overEdge, edge_app_one]

/-- **The universal property of the pullback relative to `z₀`.** Let `u` be an object of the slice
over `z₀`. A morphism `ψ : u ⟶ v` over `e : z₀ ⟶ z₁` factors through the projection
`z₀ ×_{z₁} v ⟶ v` by a unique morphism `u ⟶ z₀ ×_{z₁} v`, in the homotopy category of arrows over
`e`. -/
theorem existsUnique_comp_overEdge [C.Quasicategory]
    {u : (simplicialOvercategory (SSet.const z₀ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget e).app (op ⦋0⦌) v)) :
    ∃! φ : HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌) u) ⟶
        HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) v)),
      φ ≫ homMk (P.overEdge v) = ψ :=
  (ArrowsOver.bijective_comp (P.overEdge v) (P.isCartesianEdge_overEdge v)
    (ArrowsOver.ofSource_app_toInterval e _ _)).existsUnique ψ

end SlicePullback

end ArrowsOver

end

end HigherToposTheory
