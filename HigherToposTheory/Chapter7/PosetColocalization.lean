module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.FullVertexImageFunctor
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
public import HigherToposTheory.Chapter7.PosetConeCofinality

import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Adjunction.Opposites
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import all HigherToposTheory.Chapter2.MinimalInnerFibrations
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan

/-!
# Precomposition with a colocalization

Let `s : Q ⟶ P` be a monotone map of partially ordered sets which has a right adjoint `a` with
`s ∘ a = id`. Then `P` is a colocalization of `Q`, and precomposition with `s` identifies the
presheaves on `P` with those presheaves on `Q` which send all relations `x ≤ a (s x)` to
equivalences.

* `isFullyFaithful_pre_of_leftAdjoint`: precomposition with a colocalization of ∞-categories is
  fully faithful.
* `areHomotopic_nerveMap_op_comp`: the essential image for partially ordered sets.

In `Chapter7/FrameSheafTopos.lean` this is applied to the lower sets of a frame `P` and the map
which sends a lower set to its supremum.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem isFullyFaithful_of_iso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso f)).1

/-- **Precomposition with a colocalization is fully faithful.** Let `L : C ⟶ D` have a fully
faithful left adjoint. Then precomposition with `L` is a fully faithful functor
`Fun(D, K) ⟶ Fun(C, K)`. This is dual to a part of HTT Proposition 5.2.7.12. -/
theorem isFullyFaithful_pre_of_leftAdjoint {C D K : SSet.{u + 1}} [C.Quasicategory]
    [D.Quasicategory] [K.Quasicategory] {R : D ⟶ C} {L : C ⟶ D}
    (adj : IsQuasicategoryLeftAdjoint R L) (hR : SimplicialMap.IsFullyFaithful R) :
    SimplicialMap.IsFullyFaithful ((pre L).app K) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : K.op.Quasicategory := quasicategory_op
  let : ((ihom C).obj K).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom D).obj K).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom C).obj K).op.Quasicategory := quasicategory_op
  let : ((ihom D).obj K).op.Quasicategory := quasicategory_op
  have hL : IsLocalizationFunctor (opFunctor.map L) :=
    ⟨opFunctor.map R, adj.op, SimplicialMap.isFullyFaithful_op hR⟩
  have h₁ : SimplicialMap.IsFullyFaithful (opFunctor.map ((pre L).app K)) := by
    have h := functionSpaceOpIso_pre (D := K) L
    rw [← Iso.eq_comp_inv, Category.assoc] at h
    rw [h]
    exact (isFullyFaithful_of_iso _).comp
      ((hL.precomposition_isFullyFaithful K.op).comp (isFullyFaithful_of_iso _))
  have h₂ := SimplicialMap.isFullyFaithful_op h₁
  have h : (pre L).app K = opFunctorCompOpFunctorIso.inv.app _ ≫
      opFunctor.map (opFunctor.map ((pre L).app K)) ≫ opFunctorCompOpFunctorIso.hom.app _ := by
    have hn := opFunctorCompOpFunctorIso.hom.naturality ((pre L).app K)
    change opFunctor.map (opFunctor.map ((pre L).app K)) ≫ _ = _ at hn
    rw [hn, Iso.inv_hom_id_app_assoc]
    rfl
  rw [h]
  exact (isFullyFaithful_of_iso _).comp (h₂.comp (isFullyFaithful_of_iso _))

variable {P Q : Type (u + 1)} [PartialOrder P] [PartialOrder Q]

/-- Let `s : Q →o P` have a right adjoint `a` with `s ∘ a = id`. Then precomposition with `s` is a
fully faithful functor from presheaves on `P` to presheaves on `Q`. -/
theorem isFullyFaithful_pre_nerveMap_op_of_galoisInsertion {s : Q →o P} {a : P →o Q}
    (h : GaloisConnection s a) (hs : ∀ x, s (a x) = x) (K : SSet.{u + 1}) [K.Quasicategory] :
    SimplicialMap.IsFullyFaithful ((pre (nerveMap s.monotone.functor.op)).app K) := by
  have ha : a.monotone.functor.FullyFaithful :=
    { preimage := fun {x y} f ↦ homOfLE (by
        have := s.monotone (leOfHom f)
        change s (a x) ≤ s (a y) at this
        rwa [hs, hs] at this) }
  exact isFullyFaithful_pre_of_leftAdjoint
    (isQuasicategoryLeftAdjoint_nerveMap (_root_.GaloisConnection.adjunction h).op)
    (isFullyFaithful_nerveMap ha.op)

/-- The value of a presheaf on a partially ordered set on a relation `x ≤ y`, as an edge. -/
def posetRestrictionEdge {K : SSet.{u + 1}} (F : nerve Qᵒᵖ ⟶ K) {x y : Q} (h : x ≤ y) :
    Edge (F.app (op ⦋0⦌) (posetOpVertex y)) (F.app (op ⦋0⦌) (posetOpVertex x)) :=
  (nerve.edgeMk (homOfLE h).op).map F

/-- Let `s : Q →o P` have a right adjoint `a`. If a presheaf `F` on `Q` sends the relations
`x ≤ a (s x)` to equivalences, then `F` is equivalent to the restriction along `s` of a presheaf
on `P`, namely of `F ∘ a`. -/
theorem areHomotopic_nerveMap_op_comp {s : Q →o P} {a : P →o Q}
    (h : GaloisConnection s a) {K : SSet.{u + 1}} [K.Quasicategory] (F : nerve Qᵒᵖ ⟶ K)
    (hF : ∀ x, IsIso (homMk (posetRestrictionEdge F (h.le_u_l x)))) :
    AreHomotopic (nerveMap s.monotone.functor.op ≫ nerveMap a.monotone.functor.op ≫ F) F := by
  let α : s.monotone.functor.op ⋙ a.monotone.functor.op ⟶ 𝟭 Qᵒᵖ :=
    { app := fun x ↦ (homOfLE (h.le_u_l x.unop)).op
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (isoClass_of_equivalenceCylinder
    (nerveNatTransCylinder α ≫ F) ?_ ?_
    ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff _).2 fun x ↦ ?_))
  · rw [← Category.assoc, ι₀_nerveNatTransCylinder, ← Category.assoc]
    rfl
  · rw [← Category.assoc, ι₁_nerveNatTransCylinder]
    exact Category.id_comp F
  · obtain ⟨x, rfl⟩ := nerveVertex_surjective x
    have he : cylinderEdge (nerveNatTransCylinder α) (nerveVertex x) =
        (nerve.edgeMk (homOfLE (h.le_u_l x.unop)).op).edge := by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
      fin_cases i <;> rfl
    have he' : cylinderEdge (nerveNatTransCylinder α ≫ F) (nerveVertex x) =
        (posetRestrictionEdge F (h.le_u_l x.unop)).edge := by
      rw [cylinderEdge, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact congrArg (F.app (op ⦋1⦌)) he
    rw [he']
    exact (isIso_homMk_iff_same_edge _).2 (hF x.unop)

end

end HigherToposTheory
