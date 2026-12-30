module
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.Composition
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import HigherToposTheory.Chapter6.EffectiveEpimorphismPullbacks

/-! HTT 6.3.5.13 (b″), p. 625. For the terminal shift comparison
(Keima Akasaka, Hub #4060 comment 8021263839), keep the triangle of
the classifier when evaluating it at the last vertex of the join. -/

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection
open MarkedSSet SimplicialPresheaf.Correspondence

private abbrev rowSide (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))

private abbrev colSide (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

private noncomputable def sideEdge {X : SSet.{u}} (g : Δ[1] ⟶ X) :
    Edge (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
  (Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (show _ = stdSimplex.obj₀Equiv.symm 0 from by decide)
    (show _ = stdSimplex.obj₀Equiv.symm 1 from by decide)).map g

private theorem sideEdge_eq {X : SSet.{u}} (g : Δ[1] ⟶ X) :
    SSet.yonedaEquiv.symm (sideEdge g).edge = g := by
  change SSet.yonedaEquiv.symm (g.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1]))) = g
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.symm_apply_apply]

private def JoinedBoundary {X : SSet.{u}} (s : Δ[1] ⊗ Δ[1] ⟶ X)
    (short long right top : Δ[1] ⟶ X) : Prop :=
  let b := sideEdge (rowSide 0 ≫ s)
  let l := sideEdge (colSide 0 ≫ s)
  let r := sideEdge (colSide 1 ≫ s)
  let t := sideEdge (rowSide 1 ≫ s)
  SSet.yonedaEquiv.symm b.edge = short ∧ SSet.yonedaEquiv.symm l.edge = long ∧
    SSet.yonedaEquiv.symm r.edge = right ∧ SSet.yonedaEquiv.symm t.edge = top ∧
    homMk b ≫ homMk r = homMk l ≫ homMk t

set_option backward.isDefEq.respectTransparency false in
private theorem joinedTriangleLaw {B : SmallSimplicialCategory.{u}} {F : SimplicialPresheaf B}
    (a : ordinals.{u}.obj ⦋3⦌ ⟶ asSCat F) {v w z : B}
    (ax : a.obj ⟨⊥⟩ = old F v)
    (a₁ : a.obj ⟨ULift.up 1⟩ = old F w)
    (a₂ : a.obj ⟨ULift.up 2⟩ = old F z)
    (ay : a.obj ⟨⊤⟩ = apex F) :
    JoinedBoundary (joinedTriangleSquare ≫ homMap a ax ay)
      (joinedSquareShortEdge ≫ homMap a ax ay)
      (joinedSquareLongEdge ≫ homMap a ax ay)
      (F.translateSimplex (SSet.const ((homMap a ax a₁).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (thickeningEndpointPath (⊥ : SquareOrdinal.{u}) (ULift.up 1) bot_le))))
        (finalTriangleEdge 1 ≫ homMap a a₁ ay))
      (F.translateSimplex
        (thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{u})) (y := .mk (ULift.up 1))
          (z := .mk (ULift.up 2)) bot_le (by decide) ≫ homMap a ax a₂)
        (SSet.const ((homMap a a₂ ay).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up 2) (⊤ : SquareOrdinal.{u}) le_top))))) := by
  let s := joinedTriangleSquare ≫ homMap a ax ay
  refine ⟨?_, ?_, ?_, ?_, homMk_comp_homMk_eq_of_square (σ := s)
    (sideEdge_eq _).symm (sideEdge_eq _).symm (sideEdge_eq _).symm (sideEdge_eq _).symm⟩
  · rw [sideEdge_eq, ← Category.assoc, joinedTriangleSquare_triangle_edge (rowSide 0) 0 rfl rfl]
  · rw [sideEdge_eq, ← Category.assoc, joinedTriangleSquare_triangle_edge (colSide 0) 1 rfl rfl]
  · rw [sideEdge_eq, ← Category.assoc, joinedTriangleSquare_right (colSide 1) rfl rfl,
      Category.assoc, homMap_eComp a ax a₁ ay, ← Category.assoc, lift_map,
      forwardHom_action, SimplicialPresheaf.translateSimplex_eq, SSet.const_comp]
  · rw [sideEdge_eq, ← Category.assoc, joinedTriangleSquare_top (rowSide 1) rfl rfl,
      Category.assoc, homMap_eComp a ax a₂ ay, ← Category.assoc, lift_map,
      forwardHom_action, SimplicialPresheaf.translateSimplex_eq, SSet.const_comp]

/-- A caller may choose its own names for the four corners. The underlying
simplices determine the equation even after transporting the endpoints. -/
private theorem JoinedBoundary.comp {X : SSet.{u}} {s : Δ[1] ⊗ Δ[1] ⟶ X}
    {short long right top : Δ[1] ⟶ X} (h : JoinedBoundary s short long right top)
    {x y z t : X _⦋0⦌} {b : Edge x y} {l : Edge x z} {r : Edge y t} {a : Edge z t}
    (hb : SSet.yonedaEquiv.symm b.edge = short)
    (hl : SSet.yonedaEquiv.symm l.edge = long)
    (hr : SSet.yonedaEquiv.symm r.edge = right)
    (ha : SSet.yonedaEquiv.symm a.edge = top) :
    homMk b ≫ homMk r = homMk l ≫ homMk a := by
  obtain ⟨B, L, R, A, _⟩ := h
  rw [sideEdge_eq] at B L R A
  exact homMk_comp_homMk_eq_of_square (σ := s) (A.trans ha.symm) (B.trans hb.symm)
    (R.trans hr.symm) (L.trans hl.symm)

-- On the universal joined square the short and long edges really separate.
example : rowSide 0 ≫ joinedTriangleSquare.{u} ≠ colSide 0 ≫ joinedTriangleSquare.{u} := by
  intro h
  have e := congrArg SSet.yonedaEquiv h
  replace e := congrArg (fun g : ComposableArrows (SimplicialThickening.Path
    (⊥ : SquareOrdinal.{u}) ⊤) 1 => g.obj 1) e
  rw [joinedTriangleSquare_obj, joinedTriangleSquare_obj] at e
  change joinedTriangleSquarePath.{u} (1, 0) = joinedTriangleSquarePath (0, 1) at e
  have k := congrArg (fun p : SimplicialThickening.Path (⊥ : SquareOrdinal.{u}) ⊤ => ULift.up (1 : Fin 4) ∈ p.I) e
  simp [joinedTriangleSquarePath] at k
  exact (by decide : ¬ ((ULift.up 1 : SquareOrdinal.{u}) = ⊥ ∨ ULift.up 1 = (⊤ : SquareOrdinal.{u}))) k

end HigherToposTheory.ShiftSection
