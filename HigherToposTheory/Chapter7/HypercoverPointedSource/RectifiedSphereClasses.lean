module

import all HigherToposTheory.Chapter5.FilteredRelativeClasses
import all HigherToposTheory.Chapter5.FilteredRelativeProbes
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import HigherToposTheory.Chapter7.ProductWedgeComparison

/-! Read positive homotopy groups on the strict finite restriction-fiber colimit. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open SimplicialHomotopyGroup FilteredRelativeProbes

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev spherePoint (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  SSet.const (boundaryLastVertex n)

private theorem point_diagram_cmp {X : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ X) :
    functionSpaceDiagramPoint b ≫ (pointCotensorNatIso.app X).hom = b := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change (pointCotensorNatIso.hom.app X).app (op ⦋0⦌)
    (SSet.yonedaEquiv (functionSpaceDiagramPoint b)) = SSet.yonedaEquiv b
  rw [pointCotensorNatIso_hom_app_vertex]
  apply congrArg SSet.yonedaEquiv
  rw [functionSpaceDiagramPoint, Equiv.apply_symm_apply,
    ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    Equiv.apply_symm_apply]

private theorem pointedSpheres_isPullback (X : SSet.{u}) (n : ℕ) (b : (Δ[0] : SSet.{u}) ⟶ X) :
    IsPullback (pointedSpheres X n (SSet.yonedaEquiv b)).ι
      (SSet.stdSimplex.isTerminalObj₀.from _)
      ((pre (spherePoint n)).app X) (functionSpaceDiagramPoint b) := by
  let h := isPullback_fiber (evalAtVertex (boundaryLastVertex n) X) (SSet.yonedaEquiv b)
  refine h.of_iso' (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (pointCotensorNatIso.app X) (by simp) (by simp) ?_ ?_
  · simpa only [Iso.refl_hom, Category.id_comp] using
      (pre_const_comp_pointCotensor (X := X) (boundaryLastVertex n)).symm
  · rw [Iso.refl_hom, Category.id_comp, point_diagram_cmp,
      ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private abbrev pointedSpheresRestrictionIso (X : SSet.{u}) (n : ℕ) (b : (Δ[0] : SSet.{u}) ⟶ X) :
    (pointedSpheres X n (SSet.yonedaEquiv b) : SSet.{u}) ≅ simplicialRestrictionFiber (spherePoint n) b :=
  (pointedSpheres_isPullback X n b).isoPullback

/-- The last-vertex restriction classes are the actual based homotopy group. -/
def restrictionClassesHomotopyGroupEquiv (X : SSet.{u}) [X.KanComplex] (n : ℕ)
    (b : (Δ[0] : SSet.{u}) ⟶ X) :
    Classes (spherePoint n) b ≃ SimplicialHomotopyGroup X n (SSet.yonedaEquiv b) :=
  ((π₀Functor.mapIso (pointedSpheresRestrictionIso X n b)).toEquiv.symm).trans
    (equivPointedSpheres X n (SSet.yonedaEquiv b)).symm

private theorem pointedProbe_base {X : SSet.{u}} {n : ℕ} {b : (Δ[0] : SSet.{u}) ⟶ X}
    (a : {g : (∂Δ[n + 1] : SSet.{u}) ⟶ X // spherePoint n ≫ g = b}) :
    a.val.app (op ⦋0⦌) (boundaryLastVertex n) = SSet.yonedaEquiv b := by
  exact ((SSet.yonedaEquiv_comp (spherePoint n) a.val).trans
    (congrArg (a.val.app (op ⦋0⦌)) (SSet.yonedaEquiv_const _))).symm.trans
      (congrArg SSet.yonedaEquiv a.property)

theorem restrictionClassesHomotopyGroupEquiv_apply (X : SSet.{u}) [X.KanComplex] (n : ℕ)
    (b : (Δ[0] : SSet.{u}) ⟶ X)
    (a : {g : (∂Δ[n + 1] : SSet.{u}) ⟶ X // spherePoint n ≫ g = b}) :
    restrictionClassesHomotopyGroupEquiv X n b (classOf (spherePoint n) b a) =
      sphereClass a.val (pointedProbe_base a) := by
  let h := pointedSpheres_isPullback X n b
  let e := h.isoPullback
  have hv : e.hom.app (op ⦋0⦌) (sphereVertex a.val (pointedProbe_base a)) =
      FilteredRelativeProbes.vertex (spherePoint n) b a := by
    apply fst_vertex_injective
    rw [FilteredRelativeProbes.vertex_fst]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h.isoPullback_hom_fst (op ⦋0⦌))
      (sphereVertex a.val (pointedProbe_base a))
  change _ = (equivPointedSpheres X n (SSet.yonedaEquiv b)).symm _
  simp only [restrictionClassesHomotopyGroupEquiv, Equiv.trans_apply]
  apply congrArg (equivPointedSpheres X n (SSet.yonedaEquiv b)).symm
  apply ((π₀Functor.mapIso e).toEquiv).injective
  change (π₀Functor.mapIso e).toEquiv ((π₀Functor.mapIso e).toEquiv.symm
    (π₀.mk (FilteredRelativeProbes.vertex (spherePoint n) b a))) = _
  rw [Equiv.apply_symm_apply]
  exact (congrArg π₀.mk hv).symm

variable {P : Type u} [SmallCategory P] [CategoryTheory.IsFiltered P] {D : P ⥤ SSet.{u}} {c : Cocone D} {j : P}

/-- The positive group at the literal image of the basepoint is the finite
relative class colimit on the ordinary slice under the representing stage. -/
def rectifiedSphereColimitEquiv (hc : IsColimit c) [c.pt.KanComplex] (n : ℕ)
    (b : (Δ[0] : SSet.{u}) ⟶ D.obj j) :
    colimit (classDiagram (spherePoint (n + 1)) b) ≃
      SimplicialHomotopyGroup c.pt (n + 1) (SSet.yonedaEquiv (b ≫ c.ι.app j)) :=
  (classesColimitIso (spherePoint (n + 1)) b hc).toEquiv.trans
    (restrictionClassesHomotopyGroupEquiv c.pt (n + 1) (b ≫ c.ι.app j))

theorem rectifiedSphereColimitEquiv_leg (hc : IsColimit c) [c.pt.KanComplex]
    (hKan : ∀ k, (D.obj k).KanComplex) (n : ℕ)
    (b : (Δ[0] : SSet.{u}) ⟶ D.obj j) (k : Under j)
    (a : {g : (∂Δ[n + 2] : SSet.{u}) ⟶ D.obj k.right //
      spherePoint (n + 1) ≫ g = b ≫ D.map k.hom}) :
    letI := hKan k.right
    rectifiedSphereColimitEquiv hc n b
      (colimit.ι (classDiagram (spherePoint (n + 1)) b) k (stageClass (spherePoint (n + 1)) b k a)) =
    map (c.ι.app k.right) (SSet.yonedaEquiv (b ≫ c.ι.app j))
      (by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, c.w])
      (sphereClass a.val (pointedProbe_base a)) := by
  let := hKan k.right
  let i := spherePoint (n + 1)
  let O := classDiagram i b
  have h := ConcreteCategory.congr_hom (classesColimitIso_leg i b hc k) (stageClass i b k a)
  change (classesColimitIso i b hc).hom (colimit.ι O k (stageClass i b k a)) =
    (classCocone i b c).ι.app k (stageClass i b k a) at h
  dsimp only [rectifiedSphereColimitEquiv, Equiv.trans_apply]
  change restrictionClassesHomotopyGroupEquiv c.pt (n + 1) (b ≫ c.ι.app j) ((classesColimitIso i b hc).hom
    (colimit.ι O k (stageClass i b k a))) = _
  rw [h, classCocone_stageClass]
  refine (restrictionClassesHomotopyGroupEquiv_apply c.pt (n + 1) (b ≫ c.ι.app j) _).trans ?_
  let leg : D.obj k.right ⟶ c.pt := c.ι.app k.right
  exact (map_sphereClass leg _ _ a.val (pointedProbe_base a)).symm

end
end HigherToposTheory.HoyoisEquivalenceRecognition
