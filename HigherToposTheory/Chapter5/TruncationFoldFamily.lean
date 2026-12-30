module

public import HigherToposTheory.Chapter5.TruncationFold
public import HigherToposTheory.Chapter5.PresheafSequentialColimits

import all HigherToposTheory.Chapter5.TruncationFold
import HigherToposTheory.Chapter5.RelativeColimitProductCones
import HigherToposTheory.Chapter6.CechTruncation
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all HigherToposTheory.Chapter1.FunctorSimplicialSets

/-! Coherent folds for the colimit of a constant diagram of identity functors. -/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding simplicialJoin simplicialJoinInl simplicialJoinInr
  simplicialJoinBifunctor
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory
namespace TruncationReflection
namespace ConstantColimitFold

noncomputable section

private abbrev point (K : SSet.{u}) := stdSimplex.isTerminalObj₀.from K
private theorem point_comp {A B : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ B) :
    point A ≫ f = SSet.const (SSet.yonedaEquiv f) := by
  calc
    _ = point A ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv f) :=
      congrArg (point A ≫ ·) (Equiv.symm_apply_apply _ _).symm
    _ = _ := by rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private abbrev idVertex (C : SSet.{u}) :=
  functorSimplicialSetVertexEquiv C C |>.symm (𝟙 C)

/-- A colimit of the constant diagram in the original category gives an actual fold. -/
theorem nonempty_of_has_const_colimit {K C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌)
    (h : ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = SSet.const x ∧ IsColimitDiagram q) :
    Nonempty (ConstantColimitFold K C x) := by
  obtain ⟨q, hq, hcolim⟩ := h
  obtain ⟨d, hd, hc⟩ := CechTruncation.exists_of_isColimitDiagram hcolim
    (SSet.const x) ((SSet.comp_const _ _).trans hq.symm)
  exact ⟨⟨d, hd ▸ hcolim, hc⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem yoneda_idVertex (C : SSet.{u}) :
    SSet.yonedaEquiv (curry (fst C (Δ[0] : SSet.{u}))) = idVertex C := by
  apply (functorSimplicialSetVertexEquiv C C).injective
  rw [Equiv.apply_symm_apply]
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso
    (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u}))
  let i := (Iso.refl C ⊗ᵢ e) ≪≫ ρ_ C
  change i.inv ≫ uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry (fst C Δ[0])))) ≫
      𝟙 C = 𝟙 C
  rw [Equiv.symm_apply_apply, uncurry_curry, Category.comp_id]
  exact i.inv_hom_id

set_option backward.isDefEq.respectTransparency false in
private theorem eval_idVertex (C : SSet.{u}) (x : C _⦋0⦌) :
    (evalAtVertex x C).app (op ⦋0⦌) (idVertex C) = x := by
  rw [← yoneda_idVertex, ← SSet.yonedaEquiv_comp, comp_evalAtVertex, uncurry_curry,
    lift_fst, SSet.yonedaEquiv_const]

private theorem eval_id_const (K C : SSet.{u}) (x : C _⦋0⦌) :
    (SSet.const (idVertex C) : K ⟶ functorSimplicialSet C C) ≫ evalAtVertex x C =
      SSet.const x :=
  (SSet.const_comp (idVertex C) (evalAtVertex x C)).trans
    (congrArg (SSet.const (X := K)) (eval_idVertex C x))

set_option backward.isDefEq.respectTransparency false in
private theorem colimitFaceDiagram {K C : SSet.{u}}
    (F : ConstantColimitFold K (functorSimplicialSet C C)
      ((functorSimplicialSetVertexEquiv C C).symm (𝟙 C))) :
    simplicialRightConeDiagram.app K ≫
      (simplicialRightConeDiagram.app (simplicialRightCone K) ≫ F.diagram) =
        SSet.const (idVertex C) := by
  let q := simplicialRightConeDiagram.app (simplicialRightCone K) ≫ F.diagram
  let j := simplicialRightConeDiagram.app K
  have e : j ≫ simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      j ≫ simplicialRightConeDiagram.app (simplicialRightCone K) :=
    simplicialJoinInl_naturality j (𝟙 _)
  calc
    j ≫ q = j ≫ (simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ F.diagram) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.diagram) e.symm).trans
        (Category.assoc _ _ _))
    _ = _ := by rw [F.constantFace, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise evaluation of a colimit fold in the endofunctor quasicategory gives
the actual fold at the chosen object. -/
def evaluate {K C : SSet.{u}} [C.Quasicategory]
    (F : ConstantColimitFold K (functorSimplicialSet C C)
      ((functorSimplicialSetVertexEquiv C C).symm (𝟙 C)))
    (h : ∀ x : C _⦋0⦌, ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = SSet.const x ∧ IsColimitDiagram q)
    (x : C _⦋0⦌) : ConstantColimitFold K C x := by
  let q := simplicialRightConeDiagram.app (simplicialRightCone K) ≫ F.diagram
  have hb := F.colimitFaceDiagram
  have hq : IsColimitDiagram (q ≫ evalAtVertex x C) := by
    apply (isColimitDiagram_functorSimplicialSet_iff q (fun y ↦ ?_)).1 F.isColimit x
    rw [hb, eval_id_const K C y]
    exact h y
  refine ⟨F.diagram ≫ evalAtVertex x C, ?_, ?_⟩
  · rw [← Category.assoc]
    exact hq
  · rw [← Category.assoc, F.constantFace]
    exact eval_id_const _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- A single fold of endofunctors gives pointwise colimit folds at all original objects. -/
theorem exists_family {K C : SSet.{u}} [C.Quasicategory]
    (h : ∀ x : C _⦋0⦌, ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = SSet.const x ∧ IsColimitDiagram q) :
    Nonempty (ConstantColimitFold K (functorSimplicialSet C C)
      ((functorSimplicialSetVertexEquiv C C).symm (𝟙 C))) := by
  let : (functorSimplicialSet C C).Quasicategory := functorSimplicialSet_quasicategory C C
  apply nonempty_of_has_const_colimit
  apply exists_colimitDiagram_functorSimplicialSet
  intro x
  rw [eval_id_const K C x]
  exact h x

/-- The coherent arrow family is the transpose of the original fold in the category of
endofunctors, with the two product coordinates exchanged. -/
def arrowFamily {K C : SSet.{u}}
    (F : ConstantColimitFold K (functorSimplicialSet C C)
      ((functorSimplicialSetVertexEquiv C C).symm (𝟙 C))) :
    C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (lift (snd (Δ[1] : SSet.{u}) C) (fst (Δ[1] : SSet.{u}) C) ≫ uncurry F.edge)

set_option backward.isDefEq.respectTransparency false in
/-- The specialization of the coherent arrow family is the fold of the evaluated cone. -/
theorem arrowFamily_app {K C : SSet.{u}} [C.Quasicategory]
    (F : ConstantColimitFold K (functorSimplicialSet C C)
      ((functorSimplicialSetVertexEquiv C C).symm (𝟙 C)))
    (h : ∀ x : C _⦋0⦌, ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = SSet.const x ∧ IsColimitDiagram q)
    (x : C _⦋0⦌) :
    edgeOfArrowVertex (F.arrowFamily.app (op ⦋0⦌) x) = (F.evaluate h x).edge := by
  unfold edgeOfArrowVertex arrowFamily
  rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry, ← Category.assoc,
    ← Category.assoc]
  have hEdge : (F.evaluate h x).edge = F.edge ≫ evalAtVertex x C := by
    simp only [edge, evaluate, Category.assoc]
  rw [hEdge, comp_evalAtVertex]
  congr 1

private def slice {K C : SSet.{u}} (q : K ⟶ functorSimplicialSet C C)
    (v : (Δ[0] : SSet.{u}) ⟶ K) : C ⟶ C :=
  lift (𝟙 C) (point C ≫ v) ≫ uncurry q

set_option backward.isDefEq.respectTransparency false in
private theorem slice_naturality {A B C : SSet.{u}} (q : B ⟶ functorSimplicialSet C C)
    (i : A ⟶ B) (v : (Δ[0] : SSet.{u}) ⟶ A) :
    slice (i ≫ q) v = slice q (v ≫ i) := by
  unfold slice
  rw [uncurry_natural_left, ← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem slice_const_id {K C : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ K) :
    slice (SSet.const (idVertex C) : K ⟶ functorSimplicialSet C C) v = 𝟙 C := by
  unfold slice
  have hv : (SSet.const (idVertex C) : K ⟶ functorSimplicialSet C C) =
      point K ≫ curry (fst C (Δ[0] : SSet.{u})) := by
    let f : (Δ[0] : SSet.{u}) ⟶ functorSimplicialSet C C := curry (fst C Δ[0])
    have hId : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hf : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ (Δ[0] : SSet.{u})) ≫ f =
        SSet.const (idVertex C) := by
      rw [SSet.const_comp, ← hId, ← SSet.yonedaEquiv_comp, Category.id_comp]
      exact congrArg (SSet.const (X := K)) (yoneda_idVertex C)
    exact hf.symm.trans (congrArg (· ≫ f) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [hv, uncurry_natural_left, uncurry_curry, whiskerLeft_fst, lift_fst]

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_comp_colimitEndofunctor {J K C : SSet.{u}} [C.Quasicategory]
    (q : simplicialRightCone K ⟶ functorSimplicialSet C C)
    (hq : IsColimitDiagram q)
    (hb : simplicialRightConeDiagram.app K ≫ q = SSet.const (idVertex C))
    (h : ∀ x : C _⦋0⦌, ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = SSet.const x ∧ IsColimitDiagram q)
    (r : simplicialRightCone J ⟶ C) (hr : IsColimitDiagram r) :
    IsColimitDiagram (r ≫ slice q (simplicialRightConePoint.app K)) := by
  let A := simplicialRightCone J
  let B := simplicialRightCone K
  let p : A ⊗ B ⟶ C := lift (fst A B ≫ r) (snd A B) ≫ uncurry q
  have hq' := (isColimitDiagram_functorSimplicialSet_iff q (fun x ↦ by
    rw [hb, eval_id_const K C x]
    exact h x)).1 hq
  have hfirst (x : (Δ[0] : SSet.{u}) ⟶ A) :
      lift (point B ≫ x) (𝟙 B) ≫ p = q ≫ evalAtVertex (SSet.yonedaEquiv (x ≫ r)) C := by
    unfold p
    rw [comp_evalAtVertex, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, lift_fst, Category.assoc, lift_fst]
      exact point_comp (x ≫ r)
    · simp
      rfl
  have hsecond (x : (Δ[0] : SSet.{u}) ⟶ B) :
      lift (𝟙 A) (point A ≫ x) ≫ p = r ≫ slice q x := by
    unfold p slice
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  let terminalMap : C ⟶ (Δ[0] : SSet.{u}) := point C
  have hFib : SimplicialMap.IsCategoricalFibration terminalMap :=
    (SimplicialMap.isCategoricalFibration_iff_innerFibration_of_isTerminal _ stdSimplex.isTerminalObj₀).2
      ((quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance)
  have hc := isRelativeColimitDiagram_productRightCones terminalMap hFib p
    (fun x ↦ (isRelativeColimitDiagram_stdSimplexZero_iff _).2 ((hfirst x).symm ▸ hq' _))
    (fun y ↦ (isRelativeColimitDiagram_stdSimplexZero_iff _).2 (by
      let v := y ≫ simplicialRightConeDiagram.app K
      change IsColimitDiagram (lift (𝟙 A) (point A ≫ y ≫ simplicialRightConeDiagram.app K) ≫ p)
      have hv : r ≫ slice q v = r := by
        dsimp only [v]
        rw [← slice_naturality, hb, slice_const_id, Category.comp_id]
      exact (hsecond v).symm ▸ (hv.symm ▸ hr)))
  have hc' := (isRelativeColimitDiagram_stdSimplexZero_iff _).1 hc
  change IsColimitDiagram (lift (𝟙 A) (point A ≫ simplicialRightConePoint.app K) ≫ p) at hc'
  exact hsecond _ ▸ hc'

set_option backward.isDefEq.respectTransparency false in
private theorem arrowFamily_evaluation {K C : SSet.{u}}
    (F : ConstantColimitFold K (functorSimplicialSet C C)
      ((functorSimplicialSetVertexEquiv C C).symm (𝟙 C)))
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) :
    F.arrowFamily ≫ evalAtVertex (SSet.yonedaEquiv v) C = slice F.edge v := by
  unfold arrowFamily slice
  rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, lift_snd, lift_fst, lift_snd]
    exact (point_comp v).symm

set_option backward.isDefEq.respectTransparency false in
/-- The original family of folds preserves the supplied colimit cone. -/
theorem arrowFamily_preserves_colimit {J K C : SSet.{u}} [C.Quasicategory]
    (F : ConstantColimitFold K (functorSimplicialSet C C)
      ((functorSimplicialSetVertexEquiv C C).symm (𝟙 C)))
    (h : ∀ x : C _⦋0⦌, ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = SSet.const x ∧ IsColimitDiagram q)
    (hJ : ∀ d : J ⟶ C, ∃ q : simplicialRightCone J ⟶ C,
      simplicialRightConeDiagram.app J ≫ q = d ∧ IsColimitDiagram q)
    (r : simplicialRightCone J ⟶ C) (hr : IsColimitDiagram r) :
    IsColimitDiagram (r ≫ F.arrowFamily) := by
  let q := simplicialRightConeDiagram.app (simplicialRightCone K) ≫ F.diagram
  have hqbase := F.colimitFaceDiagram
  change IsColimitDiagram (r ≫ F.arrowFamily :
    simplicialRightCone J ⟶ functorSimplicialSet (Δ[1] : SSet.{u}) C)
  apply (isColimitDiagram_functorSimplicialSet_iff (r ≫ F.arrowFamily) (fun _ ↦ hJ _)).2
  intro x
  have hx : x = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) ∨
      x = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) := by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases j <;> decide
  rcases hx with rfl | rfl
  · have ht : slice F.edge (stdSimplex.δ (0 : Fin 2)) = 𝟙 C := by
      rw [← Category.id_comp (stdSimplex.δ (0 : Fin 2)), ← slice_naturality, edge_target]
      exact slice_const_id _
    rw [Category.assoc, arrowFamily_evaluation, ht, Category.comp_id]
    exact hr
  · have hs : slice F.edge (stdSimplex.δ (1 : Fin 2)) = slice q (simplicialRightConePoint.app K) := by
      rw [← Category.id_comp (stdSimplex.δ (1 : Fin 2)), ← slice_naturality, edge_source]
      exact (slice_naturality q (simplicialRightConePoint.app K) (𝟙 _)).trans
        (congrArg (slice q) (Category.id_comp _))
    rw [Category.assoc, arrowFamily_evaluation, hs]
    exact isColimitDiagram_comp_colimitEndofunctor q F.isColimit hqbase h r hr

end

end ConstantColimitFold
end TruncationReflection
end HigherToposTheory
