module

public import HigherToposTheory.Chapter1.StrictOvercategory
public import HigherToposTheory.Chapter2.OvercategoryRightFibration

/-!
# Projections of strict slice comparisons

The comparison from the strict topological slice is over the original
nerve. In the simplicial case we use the same Book overcategory via its
isomorphism with the shared join representation. This gives the map on
the entire strict slice, before the restriction in HTT Lemma 6.1.3.13
cited in Remark 1.2.9.1.
-/

@[expose] public section

open CategoryTheory
open LeanFormalizations.Quasicategories.EnrichedOver (Fibers)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

namespace StrictOvercategory

section Nerve

variable {C : TopologicalCategory.{u, max u v}}

/-- Projecting the comparison recovers the nerve of the strict projection. -/
theorem comparison_projection (X : C) :
    comparison X ≫ simplicialOvercategoryProjection (point X) =
      topologicalNerveMap (projection X) := by
  rw [simplicialOvercategoryProjection_homEquiv, comparison_homEquiv, nerveCone_inl]

/-- At an object over X, the comparison projects to the domain vertex. -/
theorem comparison_point_projection {X : C} (a : Slice X) :
    (point (C := category X) a ≫ comparison X) ≫ simplicialOvercategoryProjection (point X) =
      point (C := C) (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} a.left) := by
  rw [Category.assoc, comparison_projection]
  exact point_map (C := category X) a (projection X)

end Nerve

section Simplicial

open LeanFormalizations.Quasicategories (EnrichedOver.nervePoint)

variable {D : Type (max u v)} [Category.{u} D] [SimplicialCategory D] {X : D}
  (F : Fibers SSet.{u} X)

/-- The shared simplicial comparison with the Book overcategory as its target. -/
def simplicialComparison :
    letI := F.enrichment
    SimplicialNerve (Over X) ⟶ simplicialOvercategory (EnrichedOver.nervePoint X) :=
  letI := F.enrichment
  F.nerveComparison ≫ (simplicialOvercategoryIsoShared _).inv

private theorem coneTranspose_homEquiv {A B K : SSet.{u}} (p : K ⟶ B)
    (g : simplicialJoin A K ⟶ B) (h : simplicialJoinInr A K ≫ g = p) :
    (simplicialOvercategoryHomEquiv p A
      (LeanFormalizations.Quasicategories.EnrichedOver.coneTranspose p g h ≫
        (simplicialOvercategoryIsoShared p).inv)).val = g := by
  let e := (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv
    A (Under.mk p)
  let a : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight K).obj A ⟶ Under.mk p :=
    Under.homMk g h
  rw [← simplicialOvercategoryIsoShared_homEquiv]
  let i := simplicialOvercategoryIsoShared p
  have he : (e a ≫ i.inv) ≫ i.hom = e a :=
    (Category.assoc (e a) i.inv i.hom).trans ((congrArg ((e a) ≫ ·) i.inv_hom_id).trans
      (Category.comp_id _))
  exact (congrArg (fun q => (e.symm q).right) he).trans
    (congrArg (fun q => q.right) (e.symm_apply_apply a))

/-- The Book representation identifies the simplicial comparison with
the same enriched nerve cone. -/
theorem simplicialComparison_homEquiv :
    letI := F.enrichment
    (simplicialOvercategoryHomEquiv (EnrichedOver.nervePoint X) _
      (simplicialComparison F)).val = F.nerveCone := by
  let _ := F.enrichment
  exact coneTranspose_homEquiv (EnrichedOver.nervePoint X) F.nerveCone F.nerveCone_inr

/-- On the simplicial side the comparison also projects to the nerve of the
strict forgetful functor. -/
theorem simplicialComparison_projection :
    letI := F.enrichment
    simplicialComparison F ≫ simplicialOvercategoryProjection (EnrichedOver.nervePoint X) =
      SimplicialNerve.map F.forget := by
  let _ := F.enrichment
  rw [simplicialComparison, Category.assoc, ← simplicialOvercategoryIsoShared_projection,
    Iso.inv_hom_id_assoc]
  exact F.nerveComparison_projection

/-- The specialization to the Book's small simplicial categories using
the canonical pullbacks in simplicial sets. -/
abbrev smallSimplicialComparison {C : SmallSimplicialCategory.{u}} (x : C) :=
  simplicialComparison (Fibers.ofHasPullbacks SSet.{u} (ForgetEnrichment.of SSet.{u} x))

end Simplicial

end StrictOvercategory

end

end HigherToposTheory
