module

public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
public import LeanFormalizations.Quasicategories.QuasicategoryReplacement

/-!
# Left Kan extension functors along full inclusions

[HTT Example 4.3.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=306)
uses a section of restriction with pointwise left Kan values. The mixed
correspondence of Proposition 4.3.3.5 supplies its identity extension on the
cylinder. Factoring the comparison with the mixed correspondence gives an
inner anodyne cylinder inclusion as required by the preceding construction.
The section lifts to the full subcategory of left Kan diagrams on this shape.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint sectionSpace sectionSpaceRestriction)
open scoped Simplicial

universe u

namespace HigherToposTheory.LeftKanExtension

variable {Q : SSet.{u}} (p : Q ⟶ Δ[1]) (D : SSet.{u})

/-- The object predicate for the full subcategory in the construction preceding
Example 4.3.3.6. -/
@[expose]
def zeroFiberLeftKanObjects : ObjectProperty ((ihom Q).obj D).HomotopyCategory :=
  fun x ↦ IsLeftKanFromZeroFiber p
    ((functionSpaceVertexEquiv Q D).symm (SSet.HomotopyCategory.objEquiv x))

/-- The full subcategory of diagrams that are pointwise left Kan from the zero fiber. -/
abbrev zeroFiberLeftKanDiagrams : SSet.{u} :=
  fullSubcategory ((ihom Q).obj D) (zeroFiberLeftKanObjects p D)

variable {A B : SSet.{u}} {i : A ⟶ B}

/-- Restriction of an entire family to the original cylinder in HTT §4.3.3. -/
@[expose]
noncomputable def cylinderFamily (j : LeftExtensionCylinder i ⟶ Q) :
    zeroFiberLeftKanDiagrams p D ⟶ (ihom (LeftExtensionCylinder i)).obj D :=
  (fullSubcategory _ (zeroFiberLeftKanObjects p D)).ι ≫ (pre j).app D

/-- The restriction map whose section is used to define the left Kan extension functor. -/
@[expose]
noncomputable def diagramRestriction (j : LeftExtensionCylinder i ⟶ Q) :
    zeroFiberLeftKanDiagrams p D ⟶ (ihom A).obj D :=
  cylinderFamily p D j ≫ (pre (LeftExtensionCylinder.sourceIn i)).app D

end HigherToposTheory.LeftKanExtension

namespace HigherToposTheory.FullInclusionKanExtension

open LeftKanExtension

noncomputable section

variable {C D : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)

/-- Factor the actual cylinder map through an inner anodyne map. The middle
object inherits its map to the interval from the mixed correspondence. -/
def cylinderFactorization :
    MapFactorizationData innerAnodyneExtensions innerFibrations (cylinderIn P) :=
  MorphismProperty.factorizationData _ _ (cylinderIn P)

/-- The shape chosen in the construction of the left Kan extension functor. -/
abbrev kanShape : SSet.{u} := (cylinderFactorization P).Z

/-- The projection of the chosen shape to the interval. -/
def kanShapeTime : kanShape P ⟶ Δ[1] :=
  (cylinderFactorization P).p ≫ time P

@[simp, reassoc]
theorem cylinderFactorization_i_kanShapeTime :
    (cylinderFactorization P).i ≫ kanShapeTime P =
      LeftExtensionCylinder.projection (sourceInclusion P) := by
  rw [kanShapeTime, (cylinderFactorization P).fac_assoc, cylinderIn_time]

theorem kanShape_quasicategory [C.Quasicategory] : (kanShape P).Quasicategory := by
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let : InnerFibration (time P) :=
    ⟨((isCocartesianFibration_iff_shared _).1 (isCocartesianFibration_time P)).1⟩
  let : (mixed P).Quasicategory := quasicategory_of_innerFibration (time P)
  let : InnerFibration (cylinderFactorization P).p := ⟨(cylinderFactorization P).hp⟩
  exact quasicategory_of_innerFibration (cylinderFactorization P).p

theorem categoricalEquivalences_cylinderFactorization_p [C.Quasicategory] :
    categoricalEquivalences (cylinderFactorization P).p :=
  categoricalEquivalences.of_precomp _ _ (cylinderFactorization P).hi.categoricalEquivalence
    ((cylinderFactorization P).fac.symm ▸ categoricalEquivalences_cylinderIn P)

private theorem isLeftKanFromZeroFiber_kanShape_iff [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) :
    IsLeftKanFromZeroFiber (kanShapeTime P)
        ((cylinderFactorization P).p ≫ forgetTime P ≫ f) ↔ IsPointwiseLeftKan P f := by
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let : InnerFibration (time P) :=
    ⟨((isCocartesianFibration_iff_shared _).1 (isCocartesianFibration_time P)).1⟩
  let : (mixed P).Quasicategory := quasicategory_of_innerFibration (time P)
  let : (kanShape P).Quasicategory := kanShape_quasicategory P
  exact (isLeftKanFromZeroFiber_iff_of_equivalence rfl
    (categoricalEquivalences_cylinderFactorization_p P) (forgetTime P ≫ f)).trans
    (isLeftKanFromZeroFiber_forgetTime_iff P f)

variable (s : (ihom (source P)).obj D ⟶ (ihom C).obj D)

/-- The identity-edge extension of a simplicial family of diagrams on the
ambient category. -/
def identityExtensionFamily :
    (ihom (source P)).obj D ⟶ (ihom (LeftExtensionCylinder (sourceInclusion P))).obj D :=
  s ≫ (pre (cylinderIn P ≫ forgetTime P)).app D

@[simp, reassoc]
theorem identityExtensionFamily_source :
    identityExtensionFamily P s ≫ (pre (LeftExtensionCylinder.sourceIn (sourceInclusion P))).app D =
      s ≫ (pre (sourceInclusion P)).app D := by
  rw [identityExtensionFamily, Category.assoc, ← NatTrans.comp_app, ← pre_map,
    ← Category.assoc (LeftExtensionCylinder.sourceIn _) (cylinderIn P) (forgetTime P),
    sourceIn_cylinderIn, sourceIn_forgetTime]

@[simp, reassoc]
theorem identityExtensionFamily_target :
    identityExtensionFamily P s ≫ (pre (LeftExtensionCylinder.targetIn (sourceInclusion P))).app D =
      s := by
  rw [identityExtensionFamily, Category.assoc, ← NatTrans.comp_app, ← pre_map,
    targetIn_cylinderIn_assoc, targetIn_forgetTime, pre_id, NatTrans.id_app, Category.comp_id]

/-- Evaluation commutes with identity extension on every diagram simplex. -/
theorem identityExtensionFamily_uncurry {T : SSet.{u}} (a : T ⟶ (ihom (source P)).obj D) :
    uncurry (a ≫ identityExtensionFamily P s) =
      ((cylinderIn P ≫ forgetTime P) ▷ T) ≫ uncurry (a ≫ s) := by
  rw [identityExtensionFamily, ← Category.assoc, uncurry_pre_app]

@[simp]
theorem identityExtensionFamily_vertex (x : ((ihom (source P)).obj D) _⦋0⦌) :
    (functionSpaceVertexEquiv _ D).symm ((identityExtensionFamily P s).app (op ⦋0⦌) x) =
      identityExtensionCylinder P ((functionSpaceVertexEquiv C D).symm (s.app (op ⦋0⦌) x)) := by
  simp only [identityExtensionFamily, NatTrans.comp_app, types_comp_apply]
  let f := (functionSpaceVertexEquiv C D).symm (s.app (op ⦋0⦌) x)
  have hf : s.app (op ⦋0⦌) x = functionSpaceVertexEquiv C D f :=
    ((functionSpaceVertexEquiv C D).apply_symm_apply _).symm
  change (functionSpaceVertexEquiv _ D).symm
    (((pre (cylinderIn P ≫ forgetTime P)).app D).app (op ⦋0⦌) (s.app (op ⦋0⦌) x)) =
      identityExtensionCylinder P f
  rw [hf, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Category.assoc]
  apply (LeftExtensionCylinder.isPushout (sourceInclusion P)).hom_ext
  · rw [prismIn_cylinderIn_assoc, ← Category.assoc (prism P), prism_forgetTime,
      Category.assoc, prismIn_identityExtensionCylinder]
  · rw [targetIn_cylinderIn_assoc, ← Category.assoc (targetIn P), targetIn_forgetTime, Category.id_comp,
      targetIn_identityExtensionCylinder]

variable [C.Quasicategory] [D.Quasicategory]

/-- The actual map into the full subcategory of pointwise left Kan diagrams on
the chosen inner anodyne replacement. The hypothesis is the vertex condition
on the section in Corollary 4.3.2.16. -/
def leftKanDiagramSection
    (hs : ∀ x : ((ihom (source P)).obj D) _⦋0⦌,
      IsPointwiseLeftKan P ((functionSpaceVertexEquiv C D).symm (s.app (op ⦋0⦌) x))) :
    (ihom (source P)).obj D ⟶ zeroFiberLeftKanDiagrams (kanShapeTime P) D :=
  Subcomplex.lift (s ≫ (pre ((cylinderFactorization P).p ≫ forgetTime P)).app D) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    change IsLeftKanFromZeroFiber (kanShapeTime P)
      ((functionSpaceVertexEquiv _ D).symm
        (((pre ((cylinderFactorization P).p ≫ forgetTime P)).app D).app (op ⦋0⦌)
          (s.app (op ⦋0⦌) x)))
    rw [← (functionSpaceVertexEquiv C D).apply_symm_apply (s.app (op ⦋0⦌) x),
      functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Category.assoc]
    simpa using (isLeftKanFromZeroFiber_kanShape_iff P _).2 (hs x))

@[simp, reassoc]
theorem leftKanDiagramSection_cylinderFamily
    (hs : ∀ x : ((ihom (source P)).obj D) _⦋0⦌,
      IsPointwiseLeftKan P ((functionSpaceVertexEquiv C D).symm (s.app (op ⦋0⦌) x))) :
    leftKanDiagramSection P s hs ≫ cylinderFamily (kanShapeTime P) D (cylinderFactorization P).i =
      identityExtensionFamily P s := by
  rw [cylinderFamily, ← Category.assoc, leftKanDiagramSection, Subcomplex.lift_ι]
  rw [identityExtensionFamily, Category.assoc, ← NatTrans.comp_app, ← pre_map,
    (cylinderFactorization P).fac_assoc]

/-- The time-one restriction returns the original simplicial section. -/
theorem leftKanDiagramSection_target
    (hs : ∀ x : ((ihom (source P)).obj D) _⦋0⦌,
      IsPointwiseLeftKan P ((functionSpaceVertexEquiv C D).symm (s.app (op ⦋0⦌) x))) :
    leftKanDiagramSection P s hs ≫ cylinderFamily (kanShapeTime P) D (cylinderFactorization P).i ≫
      (pre (LeftExtensionCylinder.targetIn (sourceInclusion P))).app D = s := by
  rw [leftKanDiagramSection_cylinderFamily_assoc, identityExtensionFamily_target]

/-- **HTT Example 4.3.3.6.** The lifted family is a strict section of the
restriction in the preceding construction. Its cylinder restriction is
`identityExtensionFamily P s`, whose time-one restriction is exactly `s`. -/
theorem leftKanDiagramSection_diagramRestriction
    (hs : ∀ x : ((ihom (source P)).obj D) _⦋0⦌,
      IsPointwiseLeftKan P ((functionSpaceVertexEquiv C D).symm (s.app (op ⦋0⦌) x)))
    (hsec : s ≫ (pre (sourceInclusion P)).app D = 𝟙 _) :
    leftKanDiagramSection P s hs ≫ diagramRestriction (kanShapeTime P) D
        (cylinderFactorization P).i = 𝟙 _ := by
  rw [diagramRestriction, ← Category.assoc, leftKanDiagramSection_cylinderFamily,
    identityExtensionFamily_source, hsec]

/-- The terminal-base strict section space is the absolute function space,
with the first pullback projection as the forward map. -/
def terminalSectionSpaceIso {A : SSet.{u}} (g : A ⟶ ⊤_ SSet.{u}) :
    sectionSpace (terminal.from D) g ≅ (ihom A).obj D where
  hom := pullback.fst _ _
  inv := pullback.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
    ((IsTerminal.isTerminalObj (ihom A) _ terminalIsTerminal).hom_ext _ _)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := pullback.lift_fst _ _ _

omit [D.Quasicategory] in
/-- The terminal-base comparison commutes with the actual restriction maps. -/
@[reassoc]
theorem terminalSectionSpaceIso_restriction {A B : SSet.{u}} (i : A ⟶ B)
    (g : B ⟶ ⊤_ SSet.{u}) :
    sectionSpaceRestriction i (terminal.from D) g ≫ (terminalSectionSpaceIso (D := D) (i ≫ g)).hom =
      (terminalSectionSpaceIso (D := D) g).hom ≫ (pre i).app D :=
  pullback.lift_fst _ _ _

open PointwiseKanExtension in
/-- The terminal-base specialization of a section from Corollary 4.3.2.16
gives the prescribed family in Example 4.3.3.6, including its strict section
equation and its identity-edge cylinder. -/
theorem leftKanDiagramSection_of_pointwiseKanExtensionSection
    (t : sectionSpace (terminal.from D) (sourceInclusion P ≫ terminal.from C) ⟶
      sectionSpace (terminal.from D) (terminal.from C))
    (ht : t ≫ sectionSpaceRestriction (sourceInclusion P) (terminal.from D) (terminal.from C) = 𝟙 _)
    (himage : (SSet.mapHomotopyCategory t).essImage =
      pointwiseExtensionObjects P (terminal.from D) (terminal.from C)) :
    let s := (terminalSectionSpaceIso (sourceInclusion P ≫ terminal.from C)).inv ≫ t ≫
      (terminalSectionSpaceIso (terminal.from C)).hom
    ∃ l : (ihom (source P)).obj D ⟶ zeroFiberLeftKanDiagrams (kanShapeTime P) D,
      l ≫ diagramRestriction (kanShapeTime P) D (cylinderFactorization P).i = 𝟙 _ ∧
      l ≫ cylinderFamily (kanShapeTime P) D (cylinderFactorization P).i =
        identityExtensionFamily P s := by
  let e₀ := terminalSectionSpaceIso (D := D) (sourceInclusion P ≫ terminal.from C)
  let e := terminalSectionSpaceIso (D := D) (terminal.from C)
  let s := e₀.inv ≫ t ≫ e.hom
  have hr : e.hom ≫ (pre (sourceInclusion P)).app D =
      sectionSpaceRestriction (sourceInclusion P) (terminal.from D) (terminal.from C) ≫ e₀.hom :=
    (pullback.lift_fst _ _ _).symm
  have hsec : s ≫ (pre (sourceInclusion P)).app D = 𝟙 _ := by
    change (e₀.inv ≫ t ≫ e.hom) ≫ (pre (sourceInclusion P)).app D = 𝟙 _
    rw [Category.assoc, Category.assoc, hr, ← Category.assoc t, ht,
      Category.id_comp, Iso.inv_hom_id]
  have hs (x : ((ihom (source P)).obj D) _⦋0⦌) :
      IsPointwiseLeftKan P ((functionSpaceVertexEquiv C D).symm (s.app (op ⦋0⦌) x)) := by
    let y := e₀.inv.app (op ⦋0⦌) x
    let z := t.app (op ⦋0⦌) y
    have hz : pointwiseExtensionObjects P (terminal.from D) (terminal.from C)
        (SSet.HomotopyCategory.mk z) := by
      rw [← himage]
      exact ⟨SSet.HomotopyCategory.mk y, ⟨Iso.refl _⟩⟩
    have hpointwise := (mem_pointwiseExtensions_vertex P (terminal.from D) (terminal.from C) z).1
      ((mem_fullSubcategory_obj_zero _ z).2 hz)
    change IsPointwiseLeftKan P ((functionSpaceVertexEquiv C D).symm (e.hom.app (op ⦋0⦌) z))
    change IsPointwiseLeftKan P ((functionSpaceVertexEquiv C D).symm
      ((pullback.fst _ (functionSpaceDiagramPoint (terminal.from C))).app (op ⦋0⦌) z))
    rw [← strictSectionVertex_projection (terminal.from D) (terminal.from C),
      Equiv.symm_apply_apply]
    intro v
    have hc := hpointwise.pointwise v
    rwa [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff] at hc
  exact ⟨leftKanDiagramSection P s hs, leftKanDiagramSection_diagramRestriction P s hs hsec,
    leftKanDiagramSection_cylinderFamily P s hs⟩

end

end HigherToposTheory.FullInclusionKanExtension
