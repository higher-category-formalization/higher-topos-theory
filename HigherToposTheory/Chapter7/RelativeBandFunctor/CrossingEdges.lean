module

public import HigherToposTheory.Chapter7.ArrowsOverEdge

/-! # Crossing edges in the correspondence over a base edge -/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

/-- An edge from the source slice to the target slice projects to the identity
of the parameter interval. -/
public theorem crossingEdge_toInterval {X : SSet.{u}} {S Y : X _⦋0⦌} (e : Edge S Y)
    {a : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌}
    {b : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌}
    (w : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) a) ((ArrowsOver.ofTarget e).app (op ⦋0⦌) b)) :
    SSet.yonedaEquiv.symm w.edge ≫ ArrowsOver.toInterval e = 𝟙 Δ[1] := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i
  · have h0 : (Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm w.edge ≫
        ArrowsOver.toInterval e)) = stdSimplex.obj₀Equiv.symm 0 := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← SSet.δ_naturality_apply, w.src_eq]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofSource_toInterval e) (op ⦋0⦌)) a
    exact congrArg (fun r : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ stdSimplex.asOrderHom r 0) h0
  · have h1 : (Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm w.edge ≫
        ArrowsOver.toInterval e)) = stdSimplex.obj₀Equiv.symm 1 := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← SSet.δ_naturality_apply, w.tgt_eq]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofTarget_toInterval e) (op ⦋0⦌)) b
    exact congrArg (fun r : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ stdSimplex.asOrderHom r 0) h1

/-- The underlying square determines the crossing edge in the actual
correspondence. -/
public theorem crossingEdge_ext {X : SSet.{u}} {S Y : X _⦋0⦌} (e : Edge S Y)
    {a : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌}
    {b : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌}
    {w w' : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) a) ((ArrowsOver.ofTarget e).app (op ⦋0⦌) b)}
    (h : (w.map (ArrowsOver.toArrow e)).edge = (w'.map (ArrowsOver.toArrow e)).edge) :
    w = w' := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · exact (SSet.yonedaEquiv_symm_comp w.edge (ArrowsOver.toArrow e)).trans
      ((congrArg SSet.yonedaEquiv.symm h).trans
        (SSet.yonedaEquiv_symm_comp w'.edge (ArrowsOver.toArrow e)).symm)
  · exact (crossingEdge_toInterval e w).trans (crossingEdge_toInterval e w').symm

end HigherToposTheory.RelativeBandFunctor
