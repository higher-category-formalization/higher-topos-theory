module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOne
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter4.LeftKanExtensionAtObject
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

open CategoryTheory Limits MonoidalCategory Opposite SSet HomotopicalAlgebra
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LeftKanExtension HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u v

namespace HigherToposTheory.presheaves

noncomputable section

local notation "H" => toKanHomotopyCategory
local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpaceMap
private abbrev VV := (Δ[0] : SSet.{v})

set_option backward.isDefEq.respectTransparency false in
private theorem pointwise_named_vertexLinkPostcomp {C D E : SSet.{v}} [D.Quasicategory] [E.Quasicategory]
    (i : C ⟶ D) (r : D ⟶ E) (y : D _⦋0⦌) (i' : C ⟶ E) (y' : E _⦋0⦌)
    (hi : i ≫ r = i') (hy : r.app (op ⦋0⦌) y = y')
    (hr : ∀ x : C _⦋0⦌, IsIso (H.map (RM r (i.app (op ⦋0⦌) x) y))) :
    let h₀ := hi.trans (Category.id_comp _).symm
    let h₁ := (SSet.const_comp (X := VV) y r).trans (congrArg SSet.const hy)
    RightFibrationPointwiseEquivalence (Over.homMk
      (U := Over.mk (linkProjection i (SSet.const (X := VV) y)))
      (V := Over.mk (linkProjection i' (SSet.const (X := VV) y'))) (linkPostcomp h₀ h₁)
      ((linkPostcomp_projection h₀ h₁).trans (Category.comp_id _))) := by
  subst i'
  subst y'
  dsimp only
  intro w
  let x := SSet.yonedaEquiv w
  have hw : SSet.const (X := VV) x = w := const_eq w
  let e : Over.mk (linkProjection i (SSet.const (X := VV) y)) ⟶
      Over.mk (linkProjection (i ≫ r) (SSet.const (X := VV) (r.app (op ⦋0⦌) y))) :=
    Over.homMk (vertexLinkPostcomp i r y) (by
      change vertexLinkPostcomp i r y ≫ linkProjection (i ≫ r) (SSet.const (X := VV) (r.app (op ⦋0⦌) y)) =
        linkProjection i (SSet.const (X := VV) y)
      rw [vertexLinkPostcomp, linkPostcomp_projection, Category.comp_id])
  change HasSimplicialHomotopyInverse (strictFiberMap e w)
  rw [← hw]
  let v : VV ⟶ C := SSet.const x
  have hEq := vertexLink_fiberPostcomp i r x y
  change strictFiberMap e v ≫ _ = _ at hEq
  have hh := congrArg H.map hEq
  simp only [Functor.map_comp] at hh
  let : IsIso (H.map (RM r (i.app (op ⦋0⦌) x) y)) := hr x
  have hIso : IsIso (H.map (strictFiberMap e v) ≫
      H.map (sharedLinkFiberIso (i ≫ r) (SSet.const (X := VV) (r.app (op ⦋0⦌) y)) v
        (SSet.const_comp x (i ≫ r))).hom) := by
    erw [hh]
    infer_instance
  let : IsIso (H.map (strictFiberMap e v)) :=
    IsIso.of_isIso_comp_right _ (H.map
      (sharedLinkFiberIso (i ≫ r) (SSet.const (X := VV) (r.app (op ⦋0⦌) y)) v
        (SSet.const_comp x (i ≫ r))).hom)
  let : VV.KanComplex := kanComplex_standardPoint
  let : (pullback (Over.mk (linkProjection i (SSet.const (X := VV) y))).hom v).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_linkProjection _ _) _
  let : (pullback (Over.mk (linkProjection (i ≫ r) (SSet.const (X := VV) (r.app (op ⦋0⦌) y)))).hom v).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_linkProjection _ _) _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan (strictFiberMap e v)).1 inferInstance

variable {A B : SSet.{u}} {f : A ⟶ B} (F : PointwiseFamily f) (d : B _⦋0⦌)

private abbrev y := printedYonedaEvaluationVertex d
private abbrev uOne := SSet.const (X := V) (targetAt F (y d))

/-- The target coordinate of the actual chosen factorization collapses
the source prism and preserves the target. It is fully faithful on
the mixed mapping spaces from the original zero fiber to the chosen apex. -/
theorem exists_chosenTimeOne_coordinate [A.Quasicategory] [B.Quasicategory] :
    ∃ r : F.shape ⟶ B₁ (B := B),
      ((LeftExtensionCylinder.prismIn (oppositeLift f) ≫ F.fromCylinder) ≫ r =
        fst (A₀ (A := A)) (Δ[1] : SSet.{u + 1}) ≫ oppositeLift f) ∧
      s F ≫ r = oppositeLift f ∧ t F ≫ r = 𝟙 _ ∧
      ∀ x : (A₀ (A := A)) _⦋0⦌,
        IsIso (H.map (RM r ((s F).app (op ⦋0⦌) x) (targetAt F (y d)))) := by
  let δ := oppositeLift f
  let M := intervalModel δ
  let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  obtain ⟨g, _, hg, heq⟩ := exists_chosenTimeOne_model F
  have hs : s F ≫ g = M.sourceInclusion := by
    change (LeftExtensionCylinder.sourceIn δ ≫ F.fromCylinder) ≫ g = _
    rw [Category.assoc, hg]
    exact sourceIn_cylinderComparison δ
  have ht : t F ≫ g = M.targetInclusion := by
    change (LeftExtensionCylinder.targetIn δ ≫ F.fromCylinder) ≫ g = _
    rw [Category.assoc, hg]
    exact targetIn_cylinderComparison δ
  let rM := targetCoordinate δ
  refine ⟨g ≫ rM, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc F.fromCylinder, hg]
    have hp : LeftExtensionCylinder.prismIn δ ≫ timeOneCylinderComparison f =
        (cocartesianIntervalCylinder δ).hom := pushout.inl_desc ..
    rw [reassoc_of% hp, cylinder_targetCoordinate]
  · rw [← Category.assoc, hs, sourceInclusion_targetCoordinate]
  · rw [← Category.assoc, ht, targetInclusion_targetCoordinate]
  · intro x
    rw [rightMappingSpaceMap_comp, Functor.map_comp]
    have hi := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse g).1 heq).2
      ((s F).app (op ⦋0⦌) x) (targetAt F (y d))
    have hIso := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hi)
    have hx : g.app (op ⦋0⦌) ((s F).app (op ⦋0⦌) x) = M.sourceInclusion.app (op ⦋0⦌) x :=
      vertex_congr hs x
    have hy : g.app (op ⦋0⦌) (targetAt F (y d)) = M.targetInclusion.app (op ⦋0⦌) (y d) :=
      vertex_congr ht (y d)
    let P (a b : M.total _⦋0⦌) := IsIso (H.map (RM rM a b))
    have hP : P (g.app (op ⦋0⦌) ((s F).app (op ⦋0⦌) x)) (g.app (op ⦋0⦌) (targetAt F (y d))) := by
      rw [hx, hy]
      exact isIso_H_map_rightMappingSpace_targetCoordinate δ x (y d)
    exact IsIso.comp_isIso' hIso hP

set_option backward.isDefEq.respectTransparency false in
private theorem chosenTimeOne_link_inverse [A.Quasicategory] [B.Quasicategory]
    (r : F.shape ⟶ B₁ (B := B)) (hs : s F ≫ r = oppositeLift f) (ht : t F ≫ r = 𝟙 _)
    (hr : ∀ x : (A₀ (A := A)) _⦋0⦌,
      IsIso (H.map (RM r ((s F).app (op ⦋0⦌) x) (targetAt F (y d))))) :
    let hy : r.app (op ⦋0⦌) (targetAt F (y d)) = y d :=
      (vertex_congr ht (y d)).trans (by simp)
    let h₀ := hs.trans (Category.id_comp _).symm
    let h₁ := (SSet.const_comp (X := V) (targetAt F (y d)) r).trans (congrArg SSet.const hy)
    HasSimplicialHomotopyInverseOver (Over.homMk
      (U := Over.mk (linkProjection (s F) (uOne F d)))
      (V := Over.mk (linkProjection (oppositeLift f) (SSet.const (X := V) (y d)))) (linkPostcomp h₀ h₁)
      ((linkPostcomp_projection h₀ h₁).trans (Category.comp_id _))) := by
  intro hy h₀ h₁
  apply ((rightFibrationPointwiseEquivalence_tfae _ (rightFibrations_linkProjection _ _)
    (rightFibrations_linkProjection _ _)).out 1 2).1
  exact pointwise_named_vertexLinkPostcomp (s F) r (targetAt F (y d)) (oppositeLift f) (y d) hs hy hr

end
end HigherToposTheory.presheaves
