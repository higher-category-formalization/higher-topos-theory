module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Objects of compact left fibrations over filtered colimits

`IsKappaCompactLeftFibration.exists_edge_from_stage`: an object of a `κ`-compact left fibration
over a small `κ`-filtered colimit receives an edge from an object over a vertex of the diagram.
This is an input for [HTT Lemma 5.4.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=461)
(April 2017, printed p. 443), at any regular cardinal `κ`.

The restriction of the left fibration to the diagram meets every connected component of its
restriction to the colimit cone (HTT Definition 5.3.4.5). The property of receiving such an edge is
constant on components, because an edge of a right cone out of the cone point is degenerate.

The quasicategory lies in `SSet.{u}`, the filtered shapes are `w`-small, and the cardinal has an
independent universe.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem exists_edge_comp {X : SSet.{u}} [X.Quasicategory] {a b c : X _⦋0⦌}
    (e : SSet.Edge a b) (d : SSet.Edge b c) : Nonempty (SSet.Edge a c) :=
  ⟨(exists_edge_of_homotopyCategory_hom
    (SSet.HomotopyCategory.homMk e ≫ SSet.HomotopyCategory.homMk d)).choose⟩

private theorem exists_retraction_of_degenerate {X : SSet.{u}} {a b : X _⦋0⦌}
    (e : SSet.Edge a b) (he : e.edge = X.σ 0 a) :
    ∃ d : SSet.Edge b a, Nonempty (SSet.Edge.CompStruct e d (.id a)) := by
  obtain rfl : a = b := by
    rw [← e.tgt_eq, he]
    exact (ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := 0)) a).symm
  obtain rfl : e = .id a := SSet.Edge.ext he
  exact ⟨.id a, ⟨.idCompId a⟩⟩

private theorem hom_interval_eq_const (g : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (hg : stdSimplex.δ (1 : Fin 2) ≫ g = stdSimplex.δ (0 : Fin 2)) :
    g = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
  have h₀ : (SSet.yonedaEquiv g) 0 = 1 := by
    have h := congrArg SSet.yonedaEquiv hg
    rw [stdSimplex.yonedaEquiv_δ_comp] at h
    exact DFunLike.congr_fun h 0
  rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  apply SSet.yonedaEquiv.injective
  ext i
  have hm : (SSet.yonedaEquiv g) 0 ≤ (SSet.yonedaEquiv g) i :=
    stdSimplex.monotone_apply _ (Fin.zero_le i)
  rw [h₀] at hm
  have : (SSet.yonedaEquiv g) i = 1 := le_antisymm (Fin.le_last _) hm
  rw [this]
  rfl

/-- An edge of a cone starting at the cone point is degenerate. -/
private theorem edge_from_conePoint {K : SSet.{u}} {v w : (simplicialJoin K Δ[0]) _⦋0⦌}
    (e : SSet.Edge v w)
    (hv : v = simplicialRightConeVertex K) :
    e.edge = (simplicialJoin K Δ[0]).σ 0 v := by
  subst hv
  let s : (Δ[1] : SSet.{u}) ⟶ simplicialJoin K Δ[0] := SSet.yonedaEquiv.symm e.edge
  have hs : stdSimplex.δ (1 : Fin 2) ≫ s = simplicialJoinInr K Δ[0] := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.src_eq
  have hcol : s ≫ simplicialJoinColor K Δ[0] =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
    apply hom_interval_eq_const
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans
      ((simplicialJoinInr_color K Δ[0]).trans ?_))
    exact (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
  have hf : s = stdSimplex.σ (0 : Fin 1) ≫ simplicialJoinInr K Δ[0] := by
    rw [← (isPullback_simplicialJoinInr_color K Δ[0]).lift_fst s _ hcol]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have := congrArg SSet.yonedaEquiv hf
  rw [stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply] at this
  exact this

/-- **Descent to a stage.** Let `P` be a `κ`-compact left fibration over `C` and let `x` be the
colimit of a small `κ`-filtered diagram. Every object of `P` over `x` receives an edge from an
object of `P` over some vertex of the diagram. -/
theorem IsKappaCompactLeftFibration.exists_edge_from_stage {κ : Cardinal.{v}} {P : Over C}
    (hP : IsKappaCompactLeftFibration.{u, v, w} κ P) {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    (hK : HigherToposTheory.IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ C)
    (hc : IsColimitDiagram c) (z : P.left _⦋0⦌)
    (e : SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
      SSet.HomotopyCategory.mk (P.hom.app (op ⦋0⦌) z)) :
    ∃ (k : K _⦋0⦌) (z' : P.left _⦋0⦌), P.hom.app (op ⦋0⦌) z' =
      c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) ∧
        Nonempty (SSet.Edge z' z) := by
  let : C.Quasicategory := hP.1.quasicategory
  have hl : IsLeftFibration P.hom := (isLeftFibration_iff_leftFibrations _).2 hP.2.1
  let : P.left.Quasicategory := by
    let : InnerFibration P.hom := ⟨leftFibrations_le_innerFibrations _ hP.2.1⟩
    exact quasicategory_of_innerFibration P.hom
  let G := pullback P.hom c
  let q₁ : G ⟶ P.left := pullback.fst P.hom c
  let q₂ : G ⟶ simplicialRightCone K := pullback.snd P.hom c
  have hq : q₁ ≫ P.hom = q₂ ≫ c := pullback.condition
  have hq₀ {n : SimplexCategoryᵒᵖ} (w : G.obj n) :
      P.hom.app n (q₁.app n w) = c.app n (q₂.app n w) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hq n) w
  let W (w : G _⦋0⦌) : Prop := ∃ (k : K _⦋0⦌) (z' : P.left _⦋0⦌), P.hom.app (op ⦋0⦌) z' =
    c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) ∧
      Nonempty (SSet.Edge z' (q₁.app _ w))
  have hW₀ (w : G _⦋0⦌) (k : K _⦋0⦌)
      (hk : (simplicialRightConeDiagram.app K).app (op ⦋0⦌) k = q₂.app _ w) : W w :=
    ⟨k, _, (hq₀ w).trans (congrArg (c.app _) hk.symm), ⟨.id _⟩⟩
  have hW {w w' : G _⦋0⦌} (e : SSet.Edge w w') : W w ↔ W w' := by
    constructor
    · rintro ⟨k, z', hz', ⟨d⟩⟩
      exact ⟨k, z', hz', exists_edge_comp d (e.map q₁)⟩
    · rintro ⟨k, z', hz', ⟨d⟩⟩
      rcases simplicialJoin_vertex_mem_range K Δ[0] (q₂.app _ w) with ⟨k', hk'⟩ | ⟨t, ht⟩
      · exact hW₀ w k' hk'
      · have hv : q₂.app _ w = simplicialRightConeVertex K := by
          have hu : t = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
            stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
          refine ht.symm.trans ((congrArg _ hu).trans ?_)
          rw [← SSet.yonedaEquiv_comp, Category.id_comp]
          rfl
        have he : ((e.map q₁).map P.hom).edge = C.σ 0 (P.hom.app _ (q₁.app _ w)) := by
          have := edge_from_conePoint (e.map q₂) hv
          rw [SSet.Edge.map_edge, SSet.Edge.map_edge, hq₀, hq₀]
          exact (congrArg (c.app _) this).trans (SSet.σ_naturality_apply c 0 _)
        obtain ⟨b, ⟨tr⟩⟩ := exists_retraction_of_degenerate _ he
        rw [← SSet.Edge.map_id] at tr
        obtain ⟨r, -, -⟩ := exists_edge_lift_of_leftTwoHorn P.hom (hl 1 0 (by decide)) _ _ _ tr
        exact ⟨k, z', hz', exists_edge_comp d r⟩
  have hall (w : G _⦋0⦌) : W w := by
    let L := SSet.π₀.lift W fun _ _ e ↦ propext (hW e)
    let j := pullback.fst q₂ (simplicialRightConeDiagram.app K)
    have hj : simplicialGeometricWeakEquivalences j :=
      ((isKappaCompactLeftFibration_iff_geometric hP.2.1).1 hP).2 hK c hc
    have hb := (isIso_iff_bijective _).1
      (simplicialGeometricWeakEquivalences_invertedBy_components j hj)
    obtain ⟨r₀, hr₀⟩ := hb.2 (SSet.π₀.mk w)
    obtain ⟨r, rfl⟩ := SSet.π₀.mk_surjective r₀
    replace hr₀ : SSet.π₀.mk (j.app _ r) = SSet.π₀.mk w := hr₀
    have hj' : pullback.snd q₂ (simplicialRightConeDiagram.app K) ≫
        simplicialRightConeDiagram.app K = j ≫ q₂ := pullback.condition.symm
    have hr : W (j.app _ r) := hW₀ _ ((pullback.snd q₂ (simplicialRightConeDiagram.app K)).app _ r)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hj' (op ⦋0⦌)) r)
    have hL := congrArg L hr₀
    have hLW (y : G _⦋0⦌) : L (SSet.π₀.mk y) = W y := SSet.π₀.lift_mk _ _ y
    exact ((hLW _).symm.trans (hL.trans (hLW w))).mp hr
  obtain ⟨d, hd⟩ := exists_edge_of_homotopyCategory_hom e.hom
  obtain ⟨z₁, g, hz₁, -, -⟩ := exists_equivalence_lift_at_target_of_isLeftFibration P.hom hl d
    (hd ▸ e.isIso_hom)
  have hw : SSet.yonedaEquiv.symm z₁ ≫ P.hom = simplicialRightConePoint.app K ≫ c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hz₁]
    rfl
  obtain ⟨k, z', hz', ⟨a⟩⟩ := hall (SSet.yonedaEquiv (pullback.lift _ _ hw))
  have h₁ : q₁.app _ (SSet.yonedaEquiv (pullback.lift _ _ hw)) = z₁ := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  exact ⟨k, z', hz', exists_edge_comp (a.ofEq rfl h₁) g⟩

end

end HigherToposTheory
