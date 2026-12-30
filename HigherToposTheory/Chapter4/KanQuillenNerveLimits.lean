module

public import HigherToposTheory.Chapter4.BifibrantNerveSmallFullSubcategories
public import HigherToposTheory.Chapter4.SpacesColimitExistence
public import HigherToposTheory.Chapter4.SpacesLimitExistence
public import HigherToposTheory.Chapter1.KanJoyalLocalization
import all HigherToposTheory.Chapter4.FullSubcategoryLimitDetection

/-!
# HTT Corollary 4.2.4.8 for the Kan–Quillen model structure

[HTT Corollary 4.2.4.8, p. 260](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=278).
For `A` the category of simplicial sets with the Kan–Quillen model structure and
its self-enrichment, the bifibrant objects are the Kan complexes and `N(A°)` is
the ∞-category `S` of spaces. This file proves Corollary 4.2.4.8 for this `A`
without any hypothesis.

* `kanQuillenBifibrantNerveIso`: the coherent nerve `modelBifibrantNerve SSet.{u}`
  of the bifibrant objects is isomorphic to `spaces.{u}`. The isomorphism comes
  from the two inverse enriched functors between the bifibrant objects and
  `KanCat`, which are the identity on objects and on mapping complexes.
* `exists_small_colimitDiagram_kanQuillen`, `exists_small_limitDiagram_kanQuillen`:
  every diagram `K → N(A°)` on a simplicial set with small simplices extends to a
  colimit diagram and to a limit diagram. Both extensions restrict to the given
  diagram. The proofs transport the small colimits and limits of spaces,
  `exists_colimitDiagram_spaces` and `exists_limitDiagram_spaces`, along the
  isomorphism.

Two self-enrichments of simplicial sets occur in the Book. This file uses the one
that instance search finds, Mathlib's `SimplicialObject.instSimplicialCategorySSet`.
`isSimplicialModelCategory_kanQuillen` proves SM7 for the Cartesian self-enrichment
`MonoidalClosed.enrichedOrdinaryCategorySelf` instead. The two instances are not
definitionally equal at instance transparency. Their mapping complexes are naturally
isomorphic, but no comparison of the resulting nerves is formalized, so
`modelBifibrantNerve SSet.{u}` here and the nerve to which the general
`exists_small_limit_and_colimitDiagrams` applies with
`isSimplicialModelCategory_kanQuillen` are different simplicial sets. `Examples/CombinatorialModelNerveLimits.lean` instantiates the
general theorem in the second form.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
open Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] uliftEnrichment

/-- The Kan–Quillen model structure. -/
local instance kanQuillenModel : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem kanQuillen_isCofibrant (K : SSet.{u}) : IsCofibrant K :=
  (isCofibrant_iff_of_isInitial (initial.to K) initialIsInitial).2
    ((modelCategoryQuillen.cofibration_iff _).2 inferInstance)

/-- A bifibrant simplicial set, regarded as a Kan complex. -/
def kanQuillenBifibrantToKan :
    EnrichedFunctor SSet.{u} (BifibrantObjectsSimplicial SSet.{u}) KanCat.{u} where
  obj X := ⟨(ForgetEnrichment.to SSet.{u} X).down.obj,
    (kanQuillen_isFibrant_iff_kanComplex _).1 (ForgetEnrichment.to SSet.{u} X).down.property.2⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
    rfl

/-- A Kan complex, regarded as a bifibrant simplicial set. -/
def kanToKanQuillenBifibrant :
    EnrichedFunctor SSet.{u} KanCat.{u} (BifibrantObjectsSimplicial SSet.{u}) where
  obj X := ForgetEnrichment.of SSet.{u} (ULift.up ⟨X.obj, kanQuillen_isCofibrant _,
    (kanQuillen_isFibrant_iff_kanComplex _).2 X.property⟩)
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
    rfl

/-- The simplicial nerve of the bifibrant simplicial sets is the nerve of `KanCat`. -/
def kanQuillenBifibrantSimplicialNerveIso :
    SimplicialNerve (BifibrantObjectsSimplicial SSet.{u}) ≅ spaces.{u} where
  hom := SimplicialNerve.map kanQuillenBifibrantToKan
  inv := SimplicialNerve.map kanToKanQuillenBifibrant
  hom_inv_id := by
    ext n F
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun X Y ↦ ?_
    change (F.map X Y ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = F.map X Y
    simp only [Category.comp_id]
  inv_hom_id := by
    ext n F
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun X Y ↦ ?_
    change (F.map X Y ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = F.map X Y
    simp only [Category.comp_id]

/-- **`N(A°) = S` for the Kan–Quillen model structure.** The coherent nerve of the
bifibrant simplicial sets, with their simplicial mapping complexes, is isomorphic
to the ∞-category of spaces. -/
def kanQuillenBifibrantNerveIso : modelBifibrantNerve SSet.{u} ≅ spaces.{u} :=
  modelBifibrantNerveIso SSet.{u} ≪≫ kanQuillenBifibrantSimplicialNerveIso

private theorem isColimitDiagram_postcomp_iso_iff {K X Y : SSet.{u + 1}} (e : X ≅ Y)
    (f : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ X) :
    IsColimitDiagram (f ≫ e.hom) ↔ IsColimitDiagram f := by
  rw [isColimitDiagram_iff_isLimitDiagram_opposite, isColimitDiagram_iff_isLimitDiagram_opposite,
    oppositeCoconeDiagram_postcomp]
  exact (isLimitDiagram_iff_postcomp_iso_aux _ (SSet.opFunctor.mapIso e)).symm

/-- **HTT Corollary 4.2.4.8, colimits, for `A = Set_Δ` with the Kan–Quillen model
structure.** Every small diagram in `N(A°)` extends to a colimit diagram. -/
theorem exists_small_colimitDiagram_kanQuillen {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ modelBifibrantNerve SSet.{u}) :
    ∃ q : simplicialRightCone K ⟶ modelBifibrantNerve SSet.{u},
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q := by
  let e := kanQuillenBifibrantNerveIso.{u}
  obtain ⟨q, hq, hc⟩ := exists_colimitDiagram_spaces (p ≫ e.hom)
  refine ⟨q ≫ e.inv, ?_, ?_⟩
  · rw [← Category.assoc, hq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · exact (isColimitDiagram_postcomp_iso_iff e.symm q).2 hc

/-- **HTT Corollary 4.2.4.8, limits, for `A = Set_Δ` with the Kan–Quillen model
structure.** Every small diagram in `N(A°)` extends to a limit diagram. -/
theorem exists_small_limitDiagram_kanQuillen {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ modelBifibrantNerve SSet.{u}) :
    ∃ q : simplicialLeftCone K ⟶ modelBifibrantNerve SSet.{u},
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q := by
  let e := kanQuillenBifibrantNerveIso.{u}
  obtain ⟨q, hq, -, hl⟩ := exists_limitDiagram_spaces (p ≫ e.hom)
  refine ⟨q ≫ e.inv, ?_, ?_⟩
  · rw [← Category.assoc, hq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · exact (isLimitDiagram_iff_postcomp_iso_aux q e.symm).1 hl

end

end HigherToposTheory
