module

public import HigherToposTheory.Chapter5.AdjunctionEquivalences
public import HigherToposTheory.Chapter5.YonedaColimitGeneration

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Generators under small colimits and localizations

Let `L : C ⟶ D` be left adjoint to `R : D ⟶ C`, and suppose that `R` is fully faithful on homotopy
categories. If a set `A` of objects generates `C` under small colimits, in the sense of
[HTT Definition 5.1.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=345), then the objects
`L a` with `a` in `A` generate `D`: the functor `L` preserves colimits, and every object `d` of `D`
is equivalent to `L (R d)`.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- A full subcategory that contains all objects is everything. -/
theorem fullSubcategory_eq_top_of_forall {C : SSet.{v}} {P : ObjectProperty C.HomotopyCategory}
    (h : ∀ x : C _⦋0⦌, P (SSet.HomotopyCategory.mk x)) : fullSubcategory C P = ⊤ := by
  rw [eq_top_iff]
  exact fun d x _ v ↦ h (C.map v.op x)

/-- The inverse image of a full subcategory that is stable under small colimits, along a functor
which has a right adjoint, is stable under small colimits. -/
theorem IsStableUnderSmallColimits.inverseImage {C D : SSet.{v}} {L : C ⟶ D} {R : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint L R) {P : ObjectProperty D.HomotopyCategory}
    (hP : IsStableUnderSmallColimits.{u} P) :
    IsStableUnderSmallColimits.{u} (P.inverseImage (mapHomotopyCategory L)) := by
  intro K _ p c hpc hc
  have hp (k : K _⦋0⦌) :
      P (SSet.HomotopyCategory.mk ((p ≫ (fullSubcategory C _).ι ≫ L).app (op ⦋0⦌) k)) :=
    (mem_fullSubcategory_obj_zero (P.inverseImage (mapHomotopyCategory L)) _).1
      (p.app (op ⦋0⦌) k).2
  let q : K ⟶ (fullSubcategory D P : SSet.{v}) :=
    Subcomplex.lift _ (range_le_fullSubcategory_of_vertices P _ hp)
  have hq : simplicialRightConeDiagram.app K ≫ c ≫ L = q ≫ (fullSubcategory D P).ι := by
    rw [← Category.assoc, hpc, Category.assoc, Subcomplex.lift_ι]
  obtain ⟨c', -, hc'⟩ := hP q (c ≫ L) hq (h.isColimitDiagram_comp c hc)
  have hr : Subcomplex.range c ≤ fullSubcategory C (P.inverseImage (mapHomotopyCategory L)) := by
    refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
    have hx := (mem_fullSubcategory_obj_zero P _).1 (c'.app (op ⦋0⦌) x).2
    have he : (c'.app (op ⦋0⦌) x).1 = (c ≫ L).app (op ⦋0⦌) x := by
      rw [← hc']
      rfl
    rw [he] at hx
    exact hx
  refine ⟨Subcomplex.lift c hr, ?_, Subcomplex.lift_ι _ _⟩
  rw [← cancel_mono (fullSubcategory C _).ι, Category.assoc, Subcomplex.lift_ι]
  exact hpc

/-- **Generators of a localization.** Let `L` be left adjoint to a functor `R` which is fully
faithful on homotopy categories. If `A` generates the source of `L` under small colimits, then the
image of `A` under `L` generates the target. -/
theorem GeneratesUnderSmallColimits.image_leftAdjoint {C D : SSet.{v}} {L : C ⟶ D} {R : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint L R) [(mapHomotopyCategory R).Full]
    [(mapHomotopyCategory R).Faithful] {A : Set (C _⦋0⦌)}
    (hA : GeneratesUnderSmallColimits.{u} A) :
    GeneratesUnderSmallColimits.{u} (L.app (op ⦋0⦌) '' A) := by
  intro P hPA hP
  have : C.Quasicategory := h.choose.sourceQuasicategory
  have : D.Quasicategory := h.choose.targetQuasicategory
  obtain ⟨adj⟩ := h.nonempty_adjunction
  have ht := hA (P.inverseImage (mapHomotopyCategory L)) (fun x hx ↦ hPA _ ⟨x, hx, rfl⟩)
    (hP.inverseImage h)
  refine fullSubcategory_eq_top_of_forall fun d ↦ ?_
  have hd : R.app (op ⦋0⦌) d ∈
      (fullSubcategory C (P.inverseImage (mapHomotopyCategory L))).obj (op ⦋0⦌) := by
    rw [ht]
    trivial
  have hLR : P (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) (R.app (op ⦋0⦌) d))) :=
    (mem_fullSubcategory_obj_zero (P.inverseImage (mapHomotopyCategory L)) _).1 hd
  have : IsIso adj.counit := adj.counit_isIso_of_R_fully_faithful
  exact hP.mem_of_iso ((asIso adj.counit).app (SSet.HomotopyCategory.mk d)) hLR

end HigherToposTheory
