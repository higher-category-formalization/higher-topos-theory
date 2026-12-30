module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter3.MarkedStraighteningNotation
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

/-! HTT 6.3.5.13 (b″), p. 625. Evaluate both faces of the same transpose
in the terminal shift square (Keima Akasaka, Hub #4060 comment 8021263839). -/

open CategoryTheory EnrichedCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe v

namespace HigherToposTheory.ShiftSection
noncomputable section

variable {Z S : SSet.{v}} {B : SmallSimplicialCategory.{v}}
    (p : Z ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (F : SimplicialPresheafDiagram B)
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F)

private abbrev transposedVertex (s : Δ[0] ⟶ Z) :=
  straighteningJoinedVertex p φ s ≫ SimplicialPresheafDiagram.component
    (((coherentStraighteningAdjunction φ).homEquiv (Over.mk p) F).symm m)
      (straighteningLabel p φ (SSet.yonedaEquiv s))

set_option backward.isDefEq.respectTransparency false in
private theorem transposedEdge_source (e : Δ[1] ⟶ Z) :
    stdSimplex.δ (1 : Fin 2) ≫ transposedEdge p φ F m e =
      transposedVertex p φ F m (stdSimplex.δ 1 ≫ e) := by
  unfold transposedEdge
  rw [← Category.assoc, straighteningJoinedEdge_source_eq_joinedVertex]

set_option backward.isDefEq.respectTransparency false in
private theorem transposedEdge_target (e : Δ[1] ⟶ Z) :
    stdSimplex.δ (0 : Fin 2) ≫ transposedEdge p φ F m e =
      F.presheaf.translateSimplex (straighteningEdgeMorphism p φ e)
        (transposedVertex p φ F m (stdSimplex.δ 0 ≫ e)) := by
  unfold transposedEdge
  rw [← Category.assoc, straighteningJoinedEdge_target_eq_translate]
  exact SimplicialPresheaf.translateSimplex_mapValue
    (((coherentStraighteningAdjunction φ).homEquiv (Over.mk p) F).symm m) _ _

set_option backward.isDefEq.respectTransparency false in
private theorem translateCollapsed
    (A : cosimplicialThickening.{v}.obj ⦋1⦌ ⟶ B)
    (D : cosimplicialThickening.{v}.obj ⦋0⦌ ⟶ B)
    (h : cosimplicialThickening.map (SimplexCategory.σ 0) ≫ D = A)
    {x y b : B} (hx : A.obj (intervalOrdinalVertex 0) = x)
    (hy : A.obj (intervalOrdinalVertex 1) = y)
    (ex : x = b) (ey : y = b) (a : Δ[0] ⟶ F.presheaf.value y) :
    F.presheaf.translateSimplex (thickeningVertexOfPath intervalDirectPath ≫ homMap A hx hy) a ≫
      eqToHom (congrArg F.presheaf.value ex) = a ≫ eqToHom (congrArg F.presheaf.value ey) := by
  revert ex ey
  subst x y
  intro ex ey
  subst b
  subst A
  let k := cosimplicialThickening.{v}.map (SimplexCategory.σ (0 : Fin 1))
  let z : cosimplicialThickening.{v}.obj ⦋0⦌ := ⟨⟨0⟩⟩
  have hz : thickeningVertexOfPath intervalDirectPath ≫
      homMap k (show k.obj (intervalOrdinalVertex 0) = z from rfl)
        (show k.obj (intervalOrdinalVertex 1) = z from rfl) =
      toUnit Δ[0] ≫ eId SSet.{v} z := by
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₀
    exact (inferInstance : Subsingleton (SimplicialThickening.Path z.as z.as)).elim _ _
  have hc := homMap_comp (rfl : k ≫ D = k ≫ D)
    (show k.obj (intervalOrdinalVertex 0) = z from rfl)
    (show k.obj (intervalOrdinalVertex 1) = z from rfl) rfl rfl rfl rfl
  rw [← hc, ← Category.assoc, hz, Category.assoc, homMap_eId]
  exact congrArg (fun f : Δ[0] ⟶ F.presheaf.value (D.obj z) ↦ f ≫ 𝟙 _)
    (SimplicialPresheaf.translateSimplex_identity (F := F.presheaf) (x := D.obj z) a)

private theorem collapsedLabel (e : Δ[1] ⟶ Z) (s : Δ[0] ⟶ S)
    (h : e ≫ p = stdSimplex.σ 0 ≫ s) (i : Fin 2) :
    straighteningLabel p φ (SSet.yonedaEquiv (stdSimplex.δ i ≫ e)) =
      straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s) := by
  unfold straighteningLabel
  rw [← SSet.yonedaEquiv_comp, Category.assoc, h, ← Category.assoc,
    show stdSimplex.δ i ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{v}) from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, ← SSet.yonedaEquiv_comp,
    Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private def transposedFiberEdge (e : Δ[1] ⟶ Z) (s : Δ[0] ⟶ S)
    (h : e ≫ p = stdSimplex.σ 0 ≫ s) :
    Edge (SSet.yonedaEquiv (transposedVertex p φ F m (stdSimplex.δ 1 ≫ e) ≫
      eqToHom (congrArg F.presheaf.value (collapsedLabel p φ e s h 1))))
      (SSet.yonedaEquiv (transposedVertex p φ F m (stdSimplex.δ 0 ≫ e) ≫
      eqToHom (congrArg F.presheaf.value (collapsedLabel p φ e s h 0)))) := by
  refine Edge.mk (SSet.yonedaEquiv (transposedEdge p φ F m e ≫
    eqToHom (congrArg F.presheaf.value (collapsedLabel p φ e s h 1)))) ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, transposedEdge_source]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, transposedEdge_target]
    apply congrArg SSet.yonedaEquiv
    refine translateCollapsed F (edgeDiagram p φ e)
      (coherentRealizationStdSimplexIso.inv.app ⦋0⦌ ≫ coherentRealization.map s ≫ φ)
      ?_ (straighteningEdgeMorphism_source_label p φ e)
      (straighteningEdgeMorphism_target_label p φ e) (collapsedLabel p φ e s h 1)
      (collapsedLabel p φ e s h 0) _
    unfold edgeDiagram
    rw [h, Functor.map_comp, ← Category.assoc, coherentRealizationStdSimplexIso.inv.naturality]
    simp only [Category.assoc]
    rfl

private theorem transposedFiberEdge_eq (e : Δ[1] ⟶ Z) (s : Δ[0] ⟶ S)
    (h : e ≫ p = stdSimplex.σ 0 ≫ s) :
    SSet.yonedaEquiv.symm (transposedFiberEdge p φ F m e s h).edge =
      transposedEdge p φ F m e ≫
        eqToHom (congrArg F.presheaf.value (collapsedLabel p φ e s h 1)) :=
  Equiv.symm_apply_apply _ _

end
end HigherToposTheory.ShiftSection
