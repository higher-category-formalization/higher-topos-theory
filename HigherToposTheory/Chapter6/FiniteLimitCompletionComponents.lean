module

public import HigherToposTheory.Chapter6.FiniteLimitCompletionEdgeFibers
public import LeanFormalizations.Quasicategories.ComponentSubcomplexComparison
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import all HigherToposTheory.Chapter6.FiniteLimitCompletionEdgeFibers

/-!
# Components selected by finite limits

Predicates in the finite-limit completion that are invariant under natural
equivalence select unions of components in the original Cat∞ mapping space.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

variable {C E : SmallQuasicategory.{u}}

abbrev catEdge (C E : SmallQuasicategory.{u}) :=
  catInfinity.{u}.Edge (catInfinity.vertexEquiv.symm C) (catInfinity.vertexEquiv.symm E)

/-- Recover the original functor from an edge with specified endpoints. -/
def catEdgeFunctor (e : catEdge C E) : C.val ⟶ E.val :=
  catInfinity.edgeEquiv C E ⟨SSet.yonedaEquiv.symm e.edge, by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv
      (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge)) = C
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq, Equiv.apply_symm_apply], by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv
      (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge)) = E
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.tgt_eq, Equiv.apply_symm_apply]⟩

theorem yonedaEdge_eq_catEdgeFunctor (e : catEdge C E) :
    SSet.yonedaEquiv.symm e.edge = ((catInfinity.edgeEquiv C E).symm (catEdgeFunctor e)).val := by
  unfold catEdgeFunctor
  rw [Equiv.symm_apply_apply]

set_option maxHeartbeats 700000 in
private theorem catEdgeFunctor_homotopy {e f : catEdge C E} (h : HomotopyCategory.homMk e =
    HomotopyCategory.homMk f) : AreHomotopic (catEdgeFunctor e) (catEdgeFunctor f) := by
  obtain ⟨t⟩ := (homotopic_iff_homMk_eq e f).2 h
  let σ : (Δ[2] : SSet.{u+1}) ⟶ catInfinity.{u} := SSet.yonedaEquiv.symm t.simplex
  have face (i : Fin 3) {x y : catInfinity.{u} _⦋0⦌} {k : catInfinity.{u}.Edge x y}
      (hk : catInfinity.{u}.δ i t.simplex = k.edge) :
      stdSimplex.δ i ≫ σ = SSet.yonedaEquiv.symm k.edge := by
    dsimp only [σ]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, hk]
  have hi : SSet.yonedaEquiv.symm (Edge.id (catInfinity.vertexEquiv.symm C)).edge =
      ((catInfinity.edgeEquiv C C).symm (𝟙 C.val)).val := by
    have h := CatEdge.degenerateEdge_eq_identity (SSet.const (catInfinity.vertexEquiv.symm C))
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h
    rw [← h]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have hh : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u+1}) =
        stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hh, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_const]
    rfl
  obtain ⟨g, hg, hge⟩ := CatEdge.exists_triangleLongFunctor σ (𝟙 C.val) (catEdgeFunctor e)
    ((face 2 t.d₂).trans hi) ((face 0 t.d₀).trans (yonedaEdge_eq_catEdgeFunctor e))
  have hgf : g = catEdgeFunctor f := (catInfinity.edgeEquiv C E).symm.injective
    (Subtype.ext (hg.symm.trans ((face 1 t.d₁).trans (yonedaEdge_eq_catEdgeFunctor f))))
  simpa only [Category.id_comp, hgf] using hge.symm


set_option backward.isDefEq.respectTransparency false in
/-- The cylinder comparison on a vertex names exactly its original functor. -/
theorem catEdgeFunctor_homCylinderMap (v : (C ⟶[SSet.{u+1}] E) _⦋0⦌) :
    catEdgeFunctor (cylinderMappingFiberVertexEquiv _ _ ((catInfinityHomCylinderMap C E).app _ v)) =
      catInfinity.homVertexEquiv C E v := by
  let f := (SSet.unitHomEquiv (C ⟶[SSet.{u+1}] E)).symm v
  let g := catInfinity.homVertexEquiv C E v
  have hfg : catInfinity.homPointEquiv C E g = f := by
    dsimp [g, catInfinity.homVertexEquiv]
    rw [Equiv.apply_symm_apply]
  let e := (catInfinity.edgeEquiv C E).symm g
  have he : (coherentNerveEdgeOfPoint (C := catInfinitySimplicial.{u}) f).val = e.val := by
    rw [← hfg]
    simp only [coherentNerveEdgeOfPoint_eq, catInfinity.edgeEquiv, catInfinity.homVertexEquiv,
      Equiv.symm_trans_apply, Equiv.symm_symm, e]
  have hCyl : (f ▷ (Δ[1] : SSet.{u+1})) ≫ coherentHomCylinder (C := catInfinitySimplicial.{u}) C E =
      snd (𝟙_ SSet.{u+1}) Δ[1] ≫ e.val := by
    have h := fixedHomPointCylinder (T := 𝟙_ SSet.{u+1}) (C := catInfinitySimplicial.{u}) f
    rw [he, toUnit_unique (toUnit (𝟙_ SSet.{u+1})) (𝟙 _), Category.id_comp] at h
    exact h
  apply (catInfinity.edgeEquiv C E).symm.injective
  apply Subtype.ext
  rw [← yonedaEdge_eq_catEdgeFunctor, vertexEdge_edge_eq, Equiv.symm_apply_apply,
    unitHomEquiv_symm_comp, catInfinityHomCylinderMap_cylinder, hCyl, braiding_hom_snd_assoc,
    rightUnitor_inv_fst_assoc]


/-- The component predicate corresponding to the original functor property. -/
def catCylinderComponentPredicate (C E : SmallQuasicategory.{u}) (P : (C.val ⟶ E.val) → Prop)
    (hP : ∀ {f g}, AreHomotopic f g → (P f ↔ P g)) :
    π₀ (cylinderMappingFiber (catInfinity.vertexEquiv.symm C) (catInfinity.vertexEquiv.symm E)) → Prop :=
  π₀.lift (fun v ↦ P (catEdgeFunctor (cylinderMappingFiberVertexEquiv _ _ v))) (by
    intro x y e
    apply propext
    apply hP
    apply catEdgeFunctor_homotopy
    rw [← cylinderMappingFiberComponentsEquiv_mk, ← cylinderMappingFiberComponentsEquiv_mk,
      π₀.sound e])

@[simp]
theorem catCylinderComponentPredicate_mk (P : (C.val ⟶ E.val) → Prop)
    (hP : ∀ {f g}, AreHomotopic f g → (P f ↔ P g))
    (v : (cylinderMappingFiber (catInfinity.vertexEquiv.symm C) (catInfinity.vertexEquiv.symm E)) _⦋0⦌) :
    catCylinderComponentPredicate C E P hP (π₀.mk v) =
      P (catEdgeFunctor (cylinderMappingFiberVertexEquiv _ _ v)) :=
  π₀.lift_mk _ _ _

end

end HigherToposTheory.FiniteLimitColimit
