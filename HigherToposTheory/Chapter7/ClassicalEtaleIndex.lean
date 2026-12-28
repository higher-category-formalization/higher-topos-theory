module

import all HigherToposTheory.Chapter7.ClassicalEtaleRestriction
public import HigherToposTheory.Chapter7.ClassicalEtaleRefinements
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements
public import HigherToposTheory.Chapter7.EtaleRefinementComponentHomotopies
import all HigherToposTheory.Chapter7.EtaleRefinementComponentHomotopies
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Quotient

/-! The original connected affine index and the actual classical étale homotopy quotient. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents SimplicialCopower VerdierClasses

universe u

noncomputable section

variable (X : Scheme.{u})

/-- Actual simplicial étale schemes with surjective augmented matching maps. The
augmentation in the slice over X is determined by terminality. -/
public def classicalStages : ObjectProperty (SimplicialObject X.Etale) :=
  fun V => ClassicalCover X (canonicalAugmentation X V)

public abbrev ClassicalStage := (classicalStages X).FullSubcategory

private theorem composition_over_base {U V : SimplicialObject X.Etale} (f : U ⟶ V)
    (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X))) :
    f ≫ a = canonicalAugmentation X U :=
  NatTrans.ext (by funext _; exact (etaleTerminal X).hom_ext _ _)

private theorem classicalCover_iff {V : SimplicialObject X.Etale}
    (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X))) :
    ClassicalCover X a ↔ classicalStages X V := by
  have ha : a = canonicalAugmentation X V := by
    simpa only [Category.id_comp] using composition_over_base X (𝟙 V) a
  rw [ha]
  rfl

public def classicalHomotopy : HomRel (ClassicalStage X) :=
  fun _ _ f g => Nonempty (ActualRelativeHomotopy X f.hom g.hom)

private instance classicalHomotopyPrecomp : HomRel.IsStableUnderPrecomp (classicalHomotopy X) where
  comp_left := by
    rintro U V W f g g' ⟨H⟩
    exact ⟨⟨mapDiagram f.hom Δ[1] ≫ H.val,
      (atVertex_mapDiagram_assoc f.hom _ _).trans (congrArg (f.hom ≫ ·) H.property.1),
      (atVertex_mapDiagram_assoc f.hom _ _).trans (congrArg (f.hom ≫ ·) H.property.2)⟩⟩

private instance classicalHomotopyPostcomp : HomRel.IsStableUnderPostcomp (classicalHomotopy X) where
  comp_right := by
    rintro U V W f f' g ⟨H⟩
    exact ⟨⟨H.val ≫ g.hom,
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.hom) H.property.1),
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.hom) H.property.2)⟩⟩

public abbrev ClassicalIndex := CategoryTheory.Quotient (classicalHomotopy X)

public abbrev classicalClass := CategoryTheory.Quotient.functor (classicalHomotopy X)

private theorem classicalClass_map_eq_iff {U V : ClassicalStage X} (f g : U ⟶ V) :
    (classicalClass X).map f = (classicalClass X).map g ↔
      Relation.EqvGen (@classicalHomotopy X U V) f g := by
  change (classicalClass X).homRel f g ↔ _
  rw [CategoryTheory.Quotient.functor_homRel_eq_compClosure_eqvGen, HomRel.compClosure_eq_self]

/-- The quotient identifies exactly the relative homotopy classes of the actual maps. -/
public theorem classicalClass_map_eq_iff_relative {U V : ClassicalStage X} (f g : U ⟶ V) :
    (classicalClass X).map f = (classicalClass X).map g ↔
      Quotient.mk (relativeSetoid X U.obj V.obj) f.hom =
        Quotient.mk (relativeSetoid X U.obj V.obj) g.hom := by
  rw [classicalClass_map_eq_iff, Quotient.eq]
  constructor
  · intro h
    induction h with
    | rel f g h => exact Relation.EqvGen.rel f.hom g.hom h
    | refl f => exact Relation.EqvGen.refl f.hom
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    change Relation.EqvGen (fun f g => Nonempty (ActualRelativeHomotopy X f g)) _ _ at h
    have lift {k l : U.obj ⟶ V.obj}
        (hkl : Relation.EqvGen (fun f g => Nonempty (ActualRelativeHomotopy X f g)) k l) :
        Relation.EqvGen (@classicalHomotopy X U V) (ObjectProperty.homMk k)
          (ObjectProperty.homMk l) := by
      induction hkl with
      | rel k l h => exact Relation.EqvGen.rel _ _ h
      | refl k => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    exact lift h

private def realizeStrict [IsLocallyNoetherian X] :
    ConnectedAffineSplitEtaleIndex X ⥤ ClassicalStage X :=
  (classicalStages X).lift (connectedSplitSchemeDiagram X) (realize_classicalCover X)

public abbrev OriginalIndex := (connectedRefinementStages X).FullSubcategory

private abbrev realizeClass [IsLocallyNoetherian X] :=
  realizeStrict X ⋙ classicalClass X

private theorem realizeClass_map_eq [IsLocallyNoetherian X]
    {a b : ConnectedAffineSplitEtaleIndex X} {r s : a ⟶ b}
    (h : componentMap r.hom = componentMap s.hom) :
    (realizeClass X).map r = (realizeClass X).map s := by
  have hs := (componentMap_eq_iff_schemeHomotopies X r s).1 h
  clear h
  induction hs with
  | rel r s H =>
    exact CategoryTheory.Quotient.sound (r := classicalHomotopy X) H
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def realizedMap [IsLocallyNoetherian X] {a b : OriginalIndex X} (f : a ⟶ b) :
    (realizeClass X).obj (strictStage X a) ⟶ (realizeClass X).obj (strictStage X b) :=
  (realizeClass X).map (exists_strict_refinement X f).choose

private theorem realizedMap_eq [IsLocallyNoetherian X] {a b : OriginalIndex X} (f : a ⟶ b)
    (r : strictStage X a ⟶ strictStage X b) (hr : componentMap r.hom = f.hom) :
    realizedMap X f = (realizeClass X).map r :=
  realizeClass_map_eq X ((exists_strict_refinement X f).choose_spec.trans hr.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The original connected affine refinement classes map to the relative classes of
the corresponding strict morphisms of actual classical hypercovers. -/
public def classicalComparison [IsLocallyNoetherian X] : OriginalIndex X ⥤ ClassicalIndex X where
  obj a := (realizeClass X).obj (strictStage X a)
  map f := realizedMap X f
  map_id a := by
    let r : strictStage X a ⟶ strictStage X a := 𝟙 _
    have hr : componentMap r.hom = InducedCategory.Hom.hom (𝟙 a) :=
      componentMap_id (strictStage X a).obj
    exact (realizedMap_eq X (𝟙 a) r hr).trans ((realizeClass X).map_id _)
  map_comp {a b c} f g := by
    obtain ⟨r, hr⟩ := exists_strict_refinement X f
    obtain ⟨s, hs⟩ := exists_strict_refinement X g
    have hrs : componentMap (InducedCategory.Hom.hom (r ≫ s)) =
        InducedCategory.Hom.hom (f ≫ g) := by
      rw [ObjectProperty.FullSubcategory.comp_hom, componentMap_comp, hr, hs]
      rfl
    rw [realizedMap_eq X f r hr, realizedMap_eq X g s hs,
      realizedMap_eq X (f ≫ g) (r ≫ s) hrs, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem classicalComparison_map_strict [IsLocallyNoetherian X]
    {a b : ConnectedAffineSplitEtaleIndex X} (r : a ⟶ b) :
    (classicalComparison X).map ((strictToRefinementClass X).map r) =
      (realizeClass X).map r := by
  change realizedMap X ((strictToRefinementClass X).map r) = (realizeClass X).map r
  exact realizedMap_eq X ((strictToRefinementClass X).map r) r rfl

private abbrev ClassicalComma [IsLocallyNoetherian X] (V : ClassicalStage X) :=
  CostructuredArrow (classicalComparison X) ((classicalClass X).obj V)

set_option backward.isDefEq.respectTransparency false in
private def classicalArrow [IsLocallyNoetherian X] {V : ClassicalStage X}
    (b : ConnectedAffineSplitEtaleIndex X) (f : splitActual X b ⟶ V.obj) :
    ClassicalComma X V :=
  CostructuredArrow.mk (Y := (strictToRefinementClass X).obj b)
    ((classicalClass X).map (ObjectProperty.homMk f : (realizeStrict X).obj b ⟶ V))

set_option backward.isDefEq.respectTransparency false in
private theorem classicalComma_nonempty [IsLocallyNoetherian X] (V : ClassicalStage X) :
    Nonempty (ClassicalComma X V) := by
  obtain ⟨h₀, hp⟩ := V.property
  choose M hM using hp
  obtain ⟨b, r, _, _, _⟩ := exists_actual_chart_refinement X
    (canonicalAugmentation X V.obj) h₀ M hM
  exact ⟨classicalArrow X b (actualRefinement X b r)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem classicalComma_span [IsLocallyNoetherian X] {V : ClassicalStage X}
    (p q : ClassicalComma X V) :
    ∃ w : ClassicalComma X V, Nonempty (w ⟶ p) ∧ Nonempty (w ⟶ q) := by
  let b := strictStage X p.left
  let c := strictStage X q.left
  obtain ⟨f, hf⟩ := (classicalClass X).map_surjective p.hom
  obtain ⟨g, hg⟩ := (classicalClass X).map_surjective q.hom
  obtain ⟨w, r, s, _, _, _, _, _, h⟩ := exists_actual_joint_refinement X
    (canonicalAugmentation X V.obj) V.property
    (b := b) (c := c) f.hom g.hom
  let o := classicalArrow X w ((connectedSplitSchemeDiagram X).map r ≫ f.hom)
  have hp : (classicalComparison X).map ((strictToRefinementClass X).map r) ≫ p.hom =
      o.hom := by
    rw [classicalComparison_map_strict, ← hf]
    exact ((classicalClass X).map_comp ((realizeStrict X).map r) f).symm
  have hq : (classicalComparison X).map ((strictToRefinementClass X).map s) ≫ q.hom =
      o.hom := by
    rw [classicalComparison_map_strict, ← hg]
    refine ((classicalClass X).map_comp ((realizeStrict X).map s) g).symm.trans ?_
    exact (classicalClass_map_eq_iff_relative X _ _).2 h.symm
  exact ⟨o, ⟨CostructuredArrow.homMk ((strictToRefinementClass X).map r) hp⟩,
    ⟨CostructuredArrow.homMk ((strictToRefinementClass X).map s) hq⟩⟩

/-- Every actual classical target has a nonempty connected category of arrows from
the original realized index, taken in the relative homotopy quotient. -/
public theorem classicalComparison_initial [IsLocallyNoetherian X] :
    (classicalComparison X).Initial where
  out := by
    rintro ⟨V⟩
    change IsConnected (ClassicalComma X V)
    let := classicalComma_nonempty X V
    apply IsConnected.of_constant_of_preserves_morphisms
    intro α F h p q
    obtain ⟨w, ⟨r⟩, ⟨s⟩⟩ := classicalComma_span X p q
    exact (h r).symm.trans (h s)

public theorem classicalComparison_op_final [IsLocallyNoetherian X] :
    (classicalComparison X).op.Final := by
  let := classicalComparison_initial X
  infer_instance

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
