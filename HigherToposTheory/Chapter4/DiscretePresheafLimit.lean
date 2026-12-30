module

public import HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
public import HigherToposTheory.Chapter4.StrictSimplicialPresheafLimit
import HigherToposTheory.Chapter1.GeometricKanComparison

/-!
# Strict limits on the discrete simplicial index

The ordinary restriction of a native presheaf uses the original index arrows.
The strict enriched limit represents the ordinary compatible families, with
the same projections on the original objects.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.DiscreteIndex

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

variable {I : Type u} [SmallCategory I]

local instance (priority := 2000) discretePresheafEnrichment :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) discretePresheafOrdinaryEnrichment :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local notation "D" => discreteSimplicialCategory (Cat.of I)

/-- The ordinary diagram of the literal discrete enriched presheaf. -/
@[expose] def restrictPresheaf (P : SimplicialPresheaf D) : Iᵒᵖ ⥤ SSet.{u} :=
  let j : Iᵒᵖ ⥤ ForgetEnrichment SSet.{u} Dᵒᵖ :=
    { obj := fun x ↦ ForgetEnrichment.of SSet.{u} (op (show D from x.unop))
      map := fun f ↦ ForgetEnrichment.homOf SSet.{u} (point f.unop)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  j ⋙ P.forget ⋙ ForgetEnrichment.equivFunctor SSet.{u} SSet.{u}

private theorem restrictPresheaf_map (P : SimplicialPresheaf D) {x y : I} (f : x ⟶ y)
    (d : SimplexCategoryᵒᵖ) (v : (P.value y).obj d) :
    ((restrictPresheaf P).map f.op).app d v = (P.action x y).app d (f, v) := rfl

@[expose] def restrictStrictCone (P : SimplicialPresheaf D) {K : SSet.{u}}
    (c : SimplicialPresheaf.StrictCone P K) : Cone (restrictPresheaf P) where
  pt := K
  π :=
    { app := fun x ↦ c.leg x.unop
      naturality := by
        intro x y f
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro k
        let a : ((show D from y.unop) ⟶[SSet.{u}] (show D from x.unop)).obj d := f.unop
        let t : ((((show D from y.unop) ⟶[SSet.{u}] (show D from x.unop)) ⊗ K)).obj d := (a, k)
        have h := ConcreteCategory.congr_hom (congr_app (c.compatibility
          (show D from y.unop) (show D from x.unop)) d) t
        change (c.leg y.unop).app d k = ((restrictPresheaf P).map f).app d ((c.leg x.unop).app d k)
        rw [← Quiver.Hom.op_unop f, restrictPresheaf_map]
        exact h.symm }

private def extendOrdinaryCone (P : SimplicialPresheaf D) (c : Cone (restrictPresheaf P)) :
    SimplicialPresheaf.StrictCone P c.pt where
  leg x := c.π.app (op (show I from x))
  compatibility x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, k⟩
    have h := ConcreteCategory.congr_hom (congr_app (c.π.naturality f.op) d) k
    change (c.π.app (op x)).app d k = ((restrictPresheaf P).map f.op).app d ((c.π.app (op y)).app d k) at h
    rw [restrictPresheaf_map] at h
    exact h.symm

/-- The strict enriched limit has the ordinary universal property on the
original discrete index, with the original projections. -/
def strictLimitIsLimit (P : SimplicialPresheaf D) :
    IsLimit (restrictStrictCone P (SimplicialPresheaf.strictLimitCone P)) where
  lift c := (extendOrdinaryCone P c).lift
  fac c j := SimplicialPresheaf.StrictCone.lift_projection (extendOrdinaryCone P c) j.unop
  uniq c m hm := by
    apply SimplicialPresheaf.strictLimit_hom_ext
    intro j
    exact (hm (op j)).trans
      (SimplicialPresheaf.StrictCone.lift_projection (extendOrdinaryCone P c) j).symm

/-- Comparison with the ordinary limit projects to the original components. -/
@[expose] def strictLimitIso (P : SimplicialPresheaf D) :
    SimplicialPresheaf.strictLimit P ≅ limit (restrictPresheaf P) :=
  (strictLimitIsLimit P).conePointUniqueUpToIso (limit.isLimit _)

theorem strictLimitIso_hom_π (P : SimplicialPresheaf D) (j : I) :
    (strictLimitIso P).hom ≫ limit.π (restrictPresheaf P) (op j) =
      SimplicialPresheaf.strictLimitProjection (P := P) j :=
  (limit.isLimit _).fac _ _

/-- On a discrete index the strict comparison from a supplied enriched family
is the ordinary limit comparison of that same family. -/
theorem strictCone_lift_comp_limitIso (P : SimplicialPresheaf D) {K : SSet.{u}}
    (c : SimplicialPresheaf.StrictCone P K) :
    c.lift ≫ (strictLimitIso P).hom = limit.lift (restrictPresheaf P) (restrictStrictCone P c) := by
  apply limit.hom_ext
  intro j
  rw [Category.assoc, strictLimitIso_hom_π P j.unop, limit.lift_π]
  exact SimplicialPresheaf.StrictCone.lift_projection c j.unop

/-- The native comparison detects the ordinary weak-equivalence test on the
same family over the original discrete index. -/
theorem strictCone_lift_geometric_iff (P : SimplicialPresheaf D) {K : SSet.{u}}
    (c : SimplicialPresheaf.StrictCone P K) :
    simplicialGeometricWeakEquivalences c.lift ↔
      simplicialGeometricWeakEquivalences (limit.lift (restrictPresheaf P) (restrictStrictCone P c)) := by
  rw [← strictCone_lift_comp_limitIso, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]

end

end HigherToposTheory.DiscreteIndex
