module

public import HigherToposTheory.Chapter3.MarkedPresheafBarMarkedDiagonal
public import HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
public import HigherToposTheory.Chapter3.MarkedCorePushout
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarMarkedDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (H : SimplexCategoryᵒᵖ ⥤ MarkedSSet.{u})

/-- The subcomplex of the diagonal given by taking the original vertical
marked core in each horizontal degree. -/
def markedHorizontalCoreDiagonal : (markedBarDiagonalFunctor.obj (H ⋙ MarkedSSet.forget)).Subcomplex where
  obj d := (markedCore (H.obj d)).obj d
  map {d e} k a ha := by
    let a' := (markedCoreMap (H.map k)).app d ⟨a, ha⟩
    have w : a'.val = (H.map k).hom.app d a :=
      congrArg (fun f ↦ f.app d ⟨a, ha⟩) (markedCoreMap_ι (H.map k))
    change (H.obj e).obj.map k ((H.map k).hom.app d a) ∈ (markedCore (H.obj e)).obj e
    rw [← w]
    exact (markedCore (H.obj e)).map k a'.property

/-- The marked edges obtained from the diagonal of the horizontal cores
are exactly the vertical edge markings at horizontal degree one. -/
private theorem markedHorizontalCoreDiagonal_mem
    (e : (Δ[1] : SSet.{u}) ⟶ markedBarDiagonalFunctor.obj (H ⋙ MarkedSSet.forget)) :
    e ∈ (markSubcomplex (markedHorizontalCoreDiagonal H)).marked ↔
      (SSet.yonedaEquiv (X := (H.obj (op ⦋1⦌)).obj)).symm
        (SSet.yonedaEquiv (X := markedBarDiagonalFunctor.obj (H ⋙ MarkedSSet.forget)) e) ∈
          (H.obj (op ⦋1⦌)).marked := by
  let S := markedHorizontalCoreDiagonal H
  let V := H.obj (op ⦋1⦌)
  let X := markedBarDiagonalFunctor.obj (H ⋙ MarkedSSet.forget)
  let a : V.obj.obj (op ⦋1⦌) := SSet.yonedaEquiv (X := X) e
  change e ∈ (markSubcomplex S).marked ↔ SSet.yonedaEquiv.symm a ∈ V.marked
  refine ⟨?_, ?_⟩
  · rintro (⟨g, rfl⟩ | ⟨v, rfl⟩)
    · let dg : (markedBarDiagonalFunctor.obj (H ⋙ MarkedSSet.forget)).obj (op ⦋1⦌) :=
        SSet.yonedaEquiv (g ≫ S.ι)
      change SSet.yonedaEquiv.symm (show V.obj.obj (op ⦋1⦌) from dg) ∈ V.marked
      apply (edge_mem_markedCore_iff V _).1
      dsimp only [dg]
      rw [SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv g).property
    · let k := (SimplexCategory.σ (0 : Fin 1)).op
      let w := (H.map k).hom.app (op ⦋0⦌) v
      have h : SSet.yonedaEquiv (SSet.const v : Δ[1] ⟶ _) = (markedBarDiagonalFunctor.obj
          (H ⋙ MarkedSSet.forget)).map k v := by
        rw [← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)),
          SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
        rfl
      have hw : SSet.yonedaEquiv (SSet.const w : Δ[1] ⟶ V.obj) = V.obj.map k w := by
        rw [← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)),
          SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
        rfl
      let z : (markedBarDiagonalFunctor.obj (H ⋙ MarkedSSet.forget)).obj (op ⦋1⦌) :=
        SSet.yonedaEquiv (SSet.const v : Δ[1] ⟶ _)
      change SSet.yonedaEquiv.symm (show V.obj.obj (op ⦋1⦌) from z) ∈ V.marked
      dsimp only [z]
      rw [h]
      change SSet.yonedaEquiv.symm (V.obj.map k w) ∈ V.marked
      rw [← hw, Equiv.symm_apply_apply]
      exact V.const_mem w
  · intro ha
    have hs : a ∈ S.obj (op ⦋1⦌) := (edge_mem_markedCore_iff V a).2 ha
    let b : (Δ[1] : SSet.{u}) ⟶ (S : SSet.{u}) := SSet.yonedaEquiv.symm ⟨a, hs⟩
    refine Or.inl ⟨b, ?_⟩
    change b ≫ S.ι = e
    dsimp only [b]
    rw [SSet.yonedaEquiv_symm_comp]
    change (SSet.yonedaEquiv (X := X)).symm a = e
    exact Equiv.symm_apply_apply _ e

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)

private def barHorizontalDiagonalUnderlyingIso :
    markedBarDiagonalFunctor.obj (markedBarHorizontalEvaluationSimplicialObject F x ⋙ MarkedSSet.forget) ≅
      markedBarEvaluationDiagonal F x :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {d e} k ↦ by
    change ((markedBarEvaluationBisimplicial F x).obj d).map k ≫
        ((markedBarEvaluationBisimplicial F x).map k).app e ≫ 𝟙 _ =
      𝟙 _ ≫ ((markedBarEvaluationBisimplicial F x).map k).app d ≫
        ((markedBarEvaluationBisimplicial F x).obj e).map k
    rw [Category.comp_id, Category.id_comp]
    exact ((markedBarEvaluationBisimplicial F x).map k).naturality k)

private theorem barHorizontalDiagonalUnderlyingIso_marked
    (e : (Δ[1] : SSet.{u}) ⟶ markedBarDiagonalFunctor.obj
      (markedBarHorizontalEvaluationSimplicialObject F x ⋙ MarkedSSet.forget)) :
    e ∈ (markSubcomplex (markedHorizontalCoreDiagonal (markedBarHorizontalEvaluationSimplicialObject F x))).marked ↔
      e ≫ (barHorizontalDiagonalUnderlyingIso F x).hom ∈ (markedBarEvaluationDiagonalMarked F x).marked := by
  rw [markedHorizontalCoreDiagonal_mem]
  let a : ComposableArrows (MarkedBarEvaluationCategory F x (op ⦋1⦌)) 1 := SSet.yonedaEquiv e
  have he : SSet.yonedaEquiv (e ≫ (barHorizontalDiagonalUnderlyingIso F x).hom) =
      (show (markedBarEvaluationDiagonal F x).obj (op ⦋1⦌) from a) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  let b := horizontalFinalFactorization F x (op ⦋1⦌) (SSet.yonedaEquiv.symm a)
  let c := markedBarFinalFactorization F x (e ≫ (barHorizontalDiagonalUnderlyingIso F x).hom)
  change SSet.yonedaEquiv.symm b.2.value ∈ F.marked b.2.label ↔
    SSet.yonedaEquiv.symm c.2.value ∈ F.marked c.2.label
  have h : b = c := by
    unfold b c horizontalFinalFactorization markedBarFinalFactorization
    rw [Equiv.apply_symm_apply, he]
    rfl
  rw [h]

/-- The original diagonal bar marking is recovered by adjoining the
sharply marked diagonal of its horizontal coefficient cores to the
flat underlying bar along their flat intersection. -/
def markedBarDiagonalCoreMarkingIso :
    markSubcomplex (markedHorizontalCoreDiagonal (markedBarHorizontalEvaluationSimplicialObject F x)) ≅
      markedBarEvaluationDiagonalMarked F x where
  hom := ⟨(barHorizontalDiagonalUnderlyingIso F x).hom, fun {e} he ↦
    (barHorizontalDiagonalUnderlyingIso_marked F x e).1 he⟩
  inv := ⟨(barHorizontalDiagonalUnderlyingIso F x).inv, fun {e} he ↦ by
    apply (barHorizontalDiagonalUnderlyingIso_marked F x _).2
    rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  hom_inv_id := MarkedSSet.hom_ext (barHorizontalDiagonalUnderlyingIso F x).hom_inv_id
  inv_hom_id := MarkedSSet.hom_ext (barHorizontalDiagonalUnderlyingIso F x).inv_hom_id

local notation "S" => markedHorizontalCoreDiagonal (markedBarHorizontalEvaluationSimplicialObject F x)

/-- The reconstructed marking is the literal marked pushout on the
original diagonal bar. -/
theorem isPushout_markedBarDiagonalCore :
    IsPushout (flatToSharp.app (S : SSet.{u})) (flat.map (S).ι)
      (markSubcomplexInl S ≫ (markedBarDiagonalCoreMarkingIso F x).hom)
      (markSubcomplexInr S ≫ (markedBarDiagonalCoreMarkingIso F x).hom) := by
  refine (isPushout_markSubcomplex S).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (markedBarDiagonalCoreMarkingIso F x) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
