module

public import HigherToposTheory.Chapter7.ClassicalEtaleIndex
public import HigherToposTheory.Chapter7.EtaleConnectedSimplicialRealization
import all HigherToposTheory.Chapter7.ClassicalEtaleIndex
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements
import all HigherToposTheory.Chapter7.EtaleRefinementComponentHomotopies
import all HigherToposTheory.Chapter7.HypercoverIndex
import HigherToposTheory.Chapter7.VerdierMarkedIndex

/-!
# Cofilteredness of the classical étale index

For a locally Noetherian scheme, the original connected-affine refinement classes and
the actual classical étale hypercovers modulo relative homotopy are cofiltered.
Parallel arrows from a realized stage admit a single original strict refinement
whose composites have equal classes in the actual quotient.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents HypercoverFiniteRefinement HypercoverIndex StrictLocalLifting VerdierClasses
open SplitHypercoverResolution.ChartRestricted

universe u

noncomputable section

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_original_joint (a b : ConnectedAffineSplitEtaleIndex X) :
    ∃ (w : ConnectedAffineSplitEtaleIndex X) (r : w ⟶ a) (s : w ⟶ b),
      StrictLocalAcyclic (topology X) r.hom.hom.left ∧
        StrictLocalAcyclic (topology X) s.hom.hom.left := by
  obtain ⟨v, r, s, hr, hs, _⟩ :=
    exists_acyclic_joint (A := splitClass X) (a := a.obj) (b := b.obj)
      (p := a.obj.obj.hom) (q := b.obj.obj.hom) (π := 𝟙 _)
      a.obj.property.1.1 b.obj.property.1.1 (Category.comp_id _) (Category.comp_id _)
  obtain ⟨w, t, hw, ht⟩ := exists_connectedAffine_refinement X v
  exact ⟨⟨w, hw⟩, ObjectProperty.homMk (t ≫ r), ObjectProperty.homMk (t ≫ s),
    ht.comp hr, ht.comp hs⟩

set_option backward.isDefEq.respectTransparency false in
/-- A single strict chart refinement equalizes the original classes of two parallel
strict arrows. Both composites keep their original augmentation. -/
public theorem exists_original_strict_equalizer {a b : ConnectedAffineSplitEtaleIndex X}
    (f g : a ⟶ b) :
    ∃ (w : ConnectedAffineSplitEtaleIndex X) (r : w ⟶ a),
      StrictLocalAcyclic (topology X) r.hom.hom.left ∧
        (strictToRefinementClass X).map (r ≫ f) = (strictToRefinementClass X).map (r ≫ g) := by
  obtain ⟨v, r, hr, he⟩ := exists_acyclic_component_equalizer (A := splitClass X) f.hom g.hom
  obtain ⟨w, t, hw, ht⟩ := exists_connectedAffine_refinement X v
  refine ⟨⟨w, hw⟩, ObjectProperty.homMk (t ≫ r), ht.comp hr, ?_⟩
  apply ObjectProperty.hom_ext
  change componentMap ((t ≫ r) ≫ f.hom) = componentMap ((t ≫ r) ≫ g.hom)
  rw [Category.assoc, Category.assoc, componentMap_comp t, componentMap_comp t, he]

set_option backward.isDefEq.respectTransparency false in
private theorem originalIndex_nonempty : Nonempty (OriginalIndex X) := by
  let P := connectedAffine X
  let B := representableSSet (⊤_ (Site X))
  let a : ConnectedAffineSplitEtaleIndex X :=
    ⟨ofAugmentation (splitClass X) (toBase P B ≫ 𝟙 B)
      (isSplitHypercover_toBase P (topology X) _
        (StrictLocalAcyclic.id (J := topology X) (F := B))),
      resolution_generated P B⟩
  exact ⟨(strictToRefinementClass X).obj a⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original connected affine refinement classes form a cofiltered category. -/
public theorem originalIndex_isCofiltered : IsCofiltered (OriginalIndex X) where
  nonempty := originalIndex_nonempty X
  cone_objs a b := by
    obtain ⟨w, r, s, _, _⟩ := exists_original_joint X (strictStage X a) (strictStage X b)
    exact ⟨(strictToRefinementClass X).obj w,
      (strictToRefinementClass X).map r, (strictToRefinementClass X).map s, trivial⟩
  cone_maps {a b} f g := by
    obtain ⟨f', hf⟩ := exists_strict_refinement X f
    obtain ⟨g', hg⟩ := exists_strict_refinement X g
    obtain ⟨w, r, _, he⟩ := exists_original_strict_equalizer X f' g'
    have hf' : (strictToRefinementClass X).map f' = f := ObjectProperty.hom_ext _ hf
    have hg' : (strictToRefinementClass X).map g' = g := ObjectProperty.hom_ext _ hg
    rw [Functor.map_comp, Functor.map_comp, hf', hg'] at he
    exact ⟨(strictToRefinementClass X).obj w, (strictToRefinementClass X).map r, he⟩

/-- The actual augmented classical hypercovers, with arrows taken up to relative
homotopy, form a cofiltered category. -/
public theorem classicalIndex_isCofiltered : IsCofiltered (ClassicalIndex X) := by
  let := originalIndex_isCofiltered X
  let := classicalComparison_initial X
  exact IsCofiltered.of_initial (classicalComparison X)

set_option backward.isDefEq.respectTransparency false in
/-- Parallel actual maps from a realized stage are equalized in the classical
quotient by a single original strict refinement. -/
public theorem exists_actual_strict_equalizer {a : ConnectedAffineSplitEtaleIndex X}
    {V : ClassicalStage X} (f g : (connectedSplitSchemeDiagram X).obj a ⟶ V.obj) :
    ∃ (w : ConnectedAffineSplitEtaleIndex X) (r : w ⟶ a),
      Quotient.mk (relativeSetoid X ((connectedSplitSchemeDiagram X).obj w) V.obj)
          ((connectedSplitSchemeDiagram X).map r ≫ f) =
        Quotient.mk (relativeSetoid X ((connectedSplitSchemeDiagram X).obj w) V.obj)
          ((connectedSplitSchemeDiagram X).map r ≫ g) := by
  let := originalIndex_isCofiltered X
  let := classicalComparison_initial X
  let f' : (realizeStrict X).obj a ⟶ V := ObjectProperty.homMk f
  let g' : (realizeStrict X).obj a ⟶ V := ObjectProperty.homMk g
  obtain ⟨v, t, h⟩ := Functor.Initial.exists_eq (F := classicalComparison X)
    (c := (strictToRefinementClass X).obj a) ((classicalClass X).map f') ((classicalClass X).map g')
  obtain ⟨r, hr⟩ := exists_strict_refinement X t
  have ht : (strictToRefinementClass X).map r = t := ObjectProperty.hom_ext _ hr
  rw [← ht, classicalComparison_map_strict] at h
  change (classicalClass X).map ((realizeStrict X).map r) ≫ (classicalClass X).map f' =
    (classicalClass X).map ((realizeStrict X).map r) ≫ (classicalClass X).map g' at h
  rw [← Functor.map_comp, ← Functor.map_comp] at h
  exact ⟨strictStage X v, r,
    (classicalClass_map_eq_iff_relative X ((realizeStrict X).map r ≫ f')
      ((realizeStrict X).map r ≫ g')).1 h⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
