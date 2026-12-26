module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FatJoinGeneral
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.RelativeColimitConeKan
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.SmallQuasicategoryReplacement
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# Fixed-shape completion of limit cones

The reflection in [HTT Lemma 5.5.4.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=502)
uses the original restriction from cones to their base diagrams. For a fixed
shape its adjunction only needs existence of limits of that shape. The
simplicial sets of cones and of diagrams retain their original shapes.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private abbrev diagrams (K C : SSet.{u}) := (ihom K).obj C
private abbrev restrictAlong {K J : SSet.{u}} (i : K ⟶ J) (C : SSet.{u}) := (pre i).app C
private abbrev leftCone (K : SSet.{u}) := simplicialJoin (Δ[0] : SSet.{u}) K
private abbrev rightCone (K : SSet.{u}) := simplicialJoin K (Δ[0] : SSet.{u})

private theorem restrictAlong_comp {K J L C : SSet.{u}} (i : K ⟶ J) (j : J ⟶ L) :
    restrictAlong j C ≫ restrictAlong i C = restrictAlong (i ≫ j) C := by
  exact (congr_app ((internalHom (C := SSet.{u})).map_comp j.op i.op) C).symm

/-- The object property of literal cone diagrams whose apex is a limit. -/
@[expose]
def limitConeObjects (K C : SSet.{u}) : ObjectProperty ((ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj C).HomotopyCategory :=
  fun x ↦ IsLimitDiagram
    ((functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) C).symm (HomotopyCategory.objEquiv x))

/-- The object property of literal right-cone diagrams whose apex is a colimit. -/
@[expose]
def colimitConeObjects (K C : SSet.{u}) :
    ObjectProperty ((ihom (simplicialJoin K (Δ[0] : SSet.{u}))).obj C).HomotopyCategory :=
  fun x ↦ IsColimitDiagram
    ((functionSpaceVertexEquiv (simplicialJoin K (Δ[0] : SSet.{u})) C).symm
      (HomotopyCategory.objEquiv x))

/-- The actual restriction of a colimit cone to its original base diagram. -/
@[expose]
def colimitConeRestriction (K C : SSet.{u}) :
    (fullSubcategory _ (colimitConeObjects K C) : SSet.{u}) ⟶ (ihom K).obj C :=
  (fullSubcategory _ (colimitConeObjects K C)).ι ≫
    (pre (simplicialJoinInl K (Δ[0] : SSet.{u}))).app C

private abbrev colimitCones (K C : SSet.{u}) := fullSubcategory _ (colimitConeObjects K C)

private def completeColimitRestriction (K C : SSet.{u}) :
    (colimitCones K C : SSet.{u}) ⟶ diagrams K C :=
  colimitConeRestriction K C

private def restrictFullSubcategory {A B : SSet.{u}} (f : A ⟶ B)
    {P : ObjectProperty A.HomotopyCategory} {Q : ObjectProperty B.HomotopyCategory}
    (h : ∀ x : A _⦋0⦌, P (HomotopyCategory.mk x) → Q (HomotopyCategory.mk (f.app (op ⦋0⦌) x))) :
    (fullSubcategory A P : SSet.{u}) ⟶ (fullSubcategory B Q : SSet.{u}) :=
  SSet.Subcomplex.lift ((fullSubcategory A P).ι ≫ f) (range_le_fullSubcategory_of_vertices Q _ fun x ↦
    h x.val ((mem_fullSubcategory_obj_zero P x.val).1 x.property))

@[reassoc (attr := simp)]
private theorem restrictFullSubcategory_ι {A B : SSet.{u}} (f : A ⟶ B)
    {P : ObjectProperty A.HomotopyCategory} {Q : ObjectProperty B.HomotopyCategory} (h) :
    restrictFullSubcategory f (P := P) (Q := Q) h ≫ (fullSubcategory B Q).ι =
      (fullSubcategory A P).ι ≫ f := SSet.Subcomplex.lift_ι _ _

private def restrictFullSubcategoryIso {A B : SSet.{u}} (e : A ≅ B)
    {P : ObjectProperty A.HomotopyCategory} {Q : ObjectProperty B.HomotopyCategory}
    (h : ∀ x : A _⦋0⦌, P (HomotopyCategory.mk x) ↔ Q (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) x))) :
    (fullSubcategory A P : SSet.{u}) ≅ (fullSubcategory B Q : SSet.{u}) where
  hom := restrictFullSubcategory e.hom (fun x ↦ (h x).1)
  inv := restrictFullSubcategory e.inv (fun y hy ↦ (h (e.inv.app (op ⦋0⦌) y)).2 (by
    rw [show e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) y) = y from
      ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋0⦌)) y]
    exact hy))
  hom_inv_id := by
    apply (cancel_mono (fullSubcategory A P).ι).1
    simp only [Category.assoc, restrictFullSubcategory_ι, restrictFullSubcategory_ι_assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (fullSubcategory B Q).ι).1
    simp only [Category.assoc, restrictFullSubcategory_ι, restrictFullSubcategory_ι_assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem restrictAlong_id (K C : SSet.{u}) : restrictAlong (𝟙 K) C = 𝟙 (diagrams K C) := by
  exact congr_app ((internalHom (C := SSet.{u})).map_id (op K)) C

private def restrictionIso {A B : SSet.{u}} (i : A ≅ B) (C : SSet.{u}) : diagrams B C ≅ diagrams A C where
  hom := restrictAlong i.hom C
  inv := restrictAlong i.inv C
  hom_inv_id := by rw [restrictAlong_comp, Iso.inv_hom_id, restrictAlong_id]
  inv_hom_id := by rw [restrictAlong_comp, Iso.hom_inv_id, restrictAlong_id]

private def absoluteSectionIso {A C : SSet.{u}} (g : A ⟶ ⊤_ SSet.{u}) :
    sectionSpace (terminal.from C) g ≅ diagrams A C := by
  let : IsIso (functionSpaceDiagramPoint g) := isIso_of_isTerminal stdSimplex.isTerminalObj₀
    (IsTerminal.isTerminalObj (ihom A) _ terminalIsTerminal) _
  exact asIso (pullback.fst ((ihom A).map (terminal.from C)) (functionSpaceDiagramPoint g))

@[reassoc]
private theorem absoluteSectionIso_restriction {A B C : SSet.{u}} (i : A ⟶ B) (g : B ⟶ ⊤_ SSet.{u}) :
    sectionSpaceRestriction i (terminal.from C) g ≫ (absoluteSectionIso (C := C) (i ≫ g)).hom =
      (absoluteSectionIso (C := C) g).hom ≫ restrictAlong i C :=
  pullback.lift_fst _ _ _

open PointwiseKanExtension

private theorem pointwise_rightCone_iff {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (c : rightCone K ⟶ C) :
    IsPointwiseRelativeLeftKanExtension (rightConeBaseObjects K)
      ((fullSubcategory (rightCone K) (rightConeBaseObjects K)).ι ≫ c)
      (terminal.from C) (terminal.from (rightCone K)) c ↔ IsColimitDiagram c := by
  let pf := terminal.from C
  let : IsIso (terminal.from (⊤_ SSet.{u})) := isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_categoricalFibrations_terminal_from _).2
      (categoricalFibrations.of_isIso (terminal.from (⊤_ SSet.{u})))
  let : InnerFibration pf := ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _
      ((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance))).1
  have h := isPointwiseRelativeLeftKanExtension_rightCone_iff pf
    (simplicialJoinInl K Δ[0] ≫ c) (terminal.from (rightCone K)) c rfl (terminal.hom_ext _ _)
  rw [← Category.assoc, rightConeBaseIso_inv_diagram, isRelativeColimitDiagram_terminal_iff] at h
  exact h

private theorem hasPointwiseRightConeExtensions {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (hC : ∀ f : K ⟶ C, ∃ c : rightCone K ⟶ C, simplicialJoinInl K Δ[0] ≫ c = f ∧ IsColimitDiagram c) :
    HasPointwiseExtensions (rightConeBaseObjects K) (terminal.from C) (terminal.from (rightCone K)) := by
  intro F₀ _
  obtain ⟨c, hc, hcolim⟩ := hC ((rightConeBaseIso K).hom ≫ F₀)
  have h : (fullSubcategory (rightCone K) (rightConeBaseObjects K)).ι ≫ c = F₀ := by
    rw [← rightConeBaseIso_inv_diagram K, Category.assoc, hc, Iso.inv_hom_id_assoc]
  exact ⟨c, h ▸ (pointwise_rightCone_iff c).2 hcolim⟩

private theorem pointwiseExtensionObjects_iff_colimit {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (x : (sectionSpace (terminal.from C) (terminal.from (rightCone K))) _⦋0⦌) :
    pointwiseExtensionObjects (rightConeBaseObjects K) (terminal.from C) (terminal.from (rightCone K))
        (HomotopyCategory.mk x) ↔
      colimitConeObjects K C (HomotopyCategory.mk
        ((absoluteSectionIso (C := C) (terminal.from (rightCone K))).hom.app (op ⦋0⦌) x)) := by
  have h := pointwise_rightCone_iff ((strictSectionVertexEquiv (terminal.from C)
    (terminal.from (rightCone K)) x).val)
  unfold colimitConeObjects
  let e := absoluteSectionIso (C := C) (terminal.from (rightCone K))
  have eqn : HomotopyCategory.objEquiv (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) x)) =
      functionSpaceVertexEquiv _ _
        ((strictSectionVertexEquiv (terminal.from C) (terminal.from (rightCone K)) x).val) := by
    dsimp only [e, absoluteSectionIso, asIso_hom]
    rw [show HomotopyCategory.objEquiv (HomotopyCategory.mk _) = _ from Equiv.apply_symm_apply _ _]
    exact (strictSectionVertex_projection (terminal.from C) (terminal.from (rightCone K)) x).symm
  rw [eqn, Equiv.symm_apply_apply, ← mem_fullSubcategory_obj_zero
    (pointwiseExtensionObjects (rightConeBaseObjects K) (terminal.from C) (terminal.from (rightCone K))) x]
  exact (mem_pointwiseExtensions_vertex _ _ _ x).trans h

private theorem exists_colimitCompletion_quasicategory {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (hC : ∀ f : K ⟶ C, ∃ c : rightCone K ⟶ C, simplicialJoinInl K Δ[0] ≫ c = f ∧ IsColimitDiagram c) :
    ∃ s : diagrams K C ⟶ diagrams (rightCone K) C,
      s ≫ restrictAlong (simplicialJoinInl K Δ[0]) C = 𝟙 _ ∧
      IsQuasicategoryLeftAdjoint s (restrictAlong (simplicialJoinInl K Δ[0]) C) ∧
      ∀ x : (diagrams K C) _⦋0⦌, colimitConeObjects K C (HomotopyCategory.mk (s.app (op ⦋0⦌) x)) := by
  let E := ⊤_ SSet.{u}
  let : IsIso (terminal.from E) := isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  let : E.Quasicategory := (quasicategory_iff_categoricalFibrations_terminal_from _).2
    (categoricalFibrations.of_isIso (terminal.from E))
  let p := terminal.from C
  let G := terminal.from (rightCone K)
  let P := rightConeBaseObjects K
  let i := (fullSubcategory (rightCone K) P).ι
  let h : HasPointwiseExtensions P p G := hasPointwiseRightConeExtensions hC
  let : (Δ[0] : SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 ⟨innerFibrations.of_isIso _⟩
  let : (rightCone K).Quasicategory := quasicategory_simplicialJoin K (Δ[0] : SSet.{u})
  obtain ⟨s, hAdj, hs, hImage⟩ := exists_pointwiseKanExtensionSection_leftAdjoint P p G
    ((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance) h
  let A := absoluteSectionIso (C := C) (i ≫ G) ≪≫ restrictionIso (rightConeBaseIso K) C
  let B := absoluteSectionIso (C := C) G
  let t := A.inv ≫ s ≫ B.hom
  let r := restrictAlong (simplicialJoinInl K Δ[0]) C
  have hr : sectionSpaceRestriction i p G ≫ A.hom = B.hom ≫ r := by
    change _ ≫ ((absoluteSectionIso (C := C) (i ≫ G)).hom ≫ restrictAlong (rightConeBaseIso K).hom C) = _
    rw [← Category.assoc, absoluteSectionIso_restriction, Category.assoc,
      restrictAlong_comp, rightConeBaseIso_hom_ι]
  refine ⟨t, ?_, hAdj.of_endpointIso A.symm B.symm ?_ ?_, ?_⟩
  · change (A.inv ≫ s ≫ B.hom) ≫ r = 𝟙 _
    rw [Category.assoc, Category.assoc, ← hr, ← Category.assoc s, hs, Category.id_comp,
      Iso.inv_hom_id]
  · simp [t, Category.assoc]
  · change B.inv ≫ sectionSpaceRestriction i p G = r ≫ A.inv
    rw [← cancel_mono A.hom, Category.assoc, hr, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro x
    let x₀ := A.inv.app (op ⦋0⦌) x
    let y := s.app (op ⦋0⦌) x₀
    have hP : pointwiseExtensionObjects P p G (HomotopyCategory.mk y) := by
      rw [← hImage]
      exact (SSet.mapHomotopyCategory s).obj_mem_essImage (HomotopyCategory.mk x₀)
    exact (pointwiseExtensionObjects_iff_colimit y).1 hP

private theorem trivial_colimitRestriction_quasicategory {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (hC : ∀ f : K ⟶ C, ∃ c : rightCone K ⟶ C, simplicialJoinInl K Δ[0] ≫ c = f ∧ IsColimitDiagram c) :
    trivialKanFibrations (colimitConeRestriction K C) := by
  let E := ⊤_ SSet.{u}
  let : IsIso (terminal.from E) := isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  let : E.Quasicategory := (quasicategory_iff_categoricalFibrations_terminal_from _).2
    (categoricalFibrations.of_isIso (terminal.from E))
  let : (Δ[0] : SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 ⟨innerFibrations.of_isIso _⟩
  let : (rightCone K).Quasicategory := quasicategory_simplicialJoin K (Δ[0] : SSet.{u})
  let p := terminal.from C
  let G := terminal.from (rightCone K)
  let P := rightConeBaseObjects K
  let i := (fullSubcategory (rightCone K) P).ι
  let h : HasPointwiseExtensions P p G := hasPointwiseRightConeExtensions hC
  let m := pointwiseRestriction P p G
  let : IsIso (commaColimitDiagrams P p G).ι := by
    rw [commaColimitDiagrams_eq_top P p G h]
    exact (Subcomplex.topIso _).isIso_hom
  let A := asIso (commaColimitDiagrams P p G).ι ≪≫ absoluteSectionIso (C := C) (i ≫ G) ≪≫
    restrictionIso (rightConeBaseIso K) C
  let B := absoluteSectionIso (C := C) G
  let e := restrictFullSubcategoryIso B (pointwiseExtensionObjects_iff_colimit (K := K) (C := C))
  have hComm : e.hom ≫ colimitConeRestriction K C = m ≫ A.hom := by
    have he : e.hom = restrictFullSubcategory B.hom (fun x ↦ (pointwiseExtensionObjects_iff_colimit x).1) := rfl
    rw [he, colimitConeRestriction, restrictFullSubcategory_ι_assoc]
    symm
    dsimp only [A, Iso.trans_hom, asIso_hom, restrictionIso]
    change pointwiseRestriction P p G ≫ (commaColimitDiagrams P p G).ι ≫ _ = _
    rw [pointwiseRestriction_ι_assoc, absoluteSectionIso_restriction_assoc,
      restrictAlong_comp, rightConeBaseIso_hom_ι]
  apply (trivialKanFibrations.cancel_left_of_respectsIso e.hom _).1
  rw [hComm]
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction P p G
    ((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance)) (trivialKanFibrations.of_isIso _)

private abbrev rightConeMap {K J : SSet.{u}} (i : K ⟶ J) : rightCone K ⟶ rightCone J :=
  simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u}))

private theorem colimitConeObjects_restrict {K J C : SSet.{u}} [C.Quasicategory]
    {i : K ⟶ J} (hi : IsCofinal i) (x : (diagrams (rightCone J) C) _⦋0⦌) :
    colimitConeObjects J C (HomotopyCategory.mk x) ↔ colimitConeObjects K C
      (HomotopyCategory.mk ((restrictAlong (rightConeMap i) C).app (op ⦋0⦌) x)) := by
  obtain ⟨c, rfl⟩ := (functionSpaceVertexEquiv (rightCone J) C).surjective x
  have hvertex : (functionSpaceVertexEquiv (rightCone K) C).symm
      (HomotopyCategory.objEquiv (HomotopyCategory.mk
        ((restrictAlong (rightConeMap i) C).app (op ⦋0⦌)
          (functionSpaceVertexEquiv (rightCone J) C c)))) = rightConeMap i ≫ c := by
    have hh := functionSpaceVertexEquiv_pre (rightConeMap i) c
    exact ((functionSpaceVertexEquiv (rightCone K) C).symm_apply_eq).2 hh
  unfold colimitConeObjects
  rw [hvertex]
  have hx : (functionSpaceVertexEquiv (rightCone J) C).symm
      (HomotopyCategory.objEquiv (HomotopyCategory.mk (functionSpaceVertexEquiv (rightCone J) C c))) = c :=
    Equiv.symm_apply_apply _ _
  rw [hx]
  exact (hi.isColimitDiagram_reindex_iff c).symm

private theorem baseRestriction_naturality {K J C : SSet.{u}} (i : K ⟶ J) :
    restrictAlong (rightConeMap i) C ≫ restrictAlong (simplicialJoinInl K Δ[0]) C =
      restrictAlong (simplicialJoinInl J Δ[0]) C ≫ restrictAlong i C := by
  have h : simplicialJoinInl K Δ[0] ≫ rightConeMap i =
      i ≫ simplicialJoinInl J Δ[0] := (simplicialRightConeDiagram.naturality i).symm
  rw [restrictAlong_comp, restrictAlong_comp, h]

private theorem exists_colimitDiagram_extension {K J C : SSet.{u}} [C.Quasicategory]
    {i : K ⟶ J} [Mono i] (hi : IsRightAnodyne i) (f : J ⟶ C)
    (c : rightCone K ⟶ C) (hc : simplicialJoinInl K Δ[0] ≫ c = i ≫ f) (hcolim : IsColimitDiagram c) :
    ∃ d : rightCone J ⟶ C, simplicialJoinInl J Δ[0] ≫ d = f ∧ IsColimitDiagram d := by
  let x := (simplicialUndercategoryVertexEquiv (i ≫ f)).symm ⟨c, hc⟩
  have hx : IsInfinityColimit (i ≫ f) x := (isInfinityColimit_iff_isColimitDiagram _ x).2
    (by simpa only [x, Equiv.apply_symm_apply] using hcolim)
  let r := simplicialUndercategoryChange (r := i ≫ f) f i (𝟙 C) (by simp)
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_simplicialUndercategoryRestrict i hi f)
  let y := s.app (op ⦋0⦌) x
  have hy : r.app (op ⦋0⦌) y = x :=
    ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) x
  have hy' : IsInfinityColimit f y := ((isCofinal_of_isRightAnodyne hi).isInitial_simplicialUndercategoryRestrict_iff f y).2
    (by rwa [hy])
  exact ⟨_, (simplicialUndercategoryVertexEquiv f y).property,
    (isInfinityColimit_iff_isColimitDiagram f y).1 hy'⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem trivial_colimitRestriction_of_replacement {K J C : SSet.{u}} [C.Quasicategory]
    (i : K ⟶ J) (hi : IsCofinal i)
    (h₀ : trivialKanFibrations (restrictAlong i C))
    (h₁ : trivialKanFibrations (restrictAlong (rightConeMap i) C))
    (hJ : trivialKanFibrations (colimitConeRestriction J C)) :
    trivialKanFibrations (colimitConeRestriction K C) := by
  let a := restrictAlong i C
  let b := restrictAlong (rightConeMap i) C
  have hb : trivialKanFibrations b := h₁
  obtain ⟨v, hv⟩ := exists_section_of_trivialKanFibrations hb
  have hc (x : (diagrams (rightCone K) C) _⦋0⦌) :
      colimitConeObjects K C (HomotopyCategory.mk x) →
        colimitConeObjects J C (HomotopyCategory.mk (v.app (op ⦋0⦌) x)) := by
    intro hx
    have eqn : b.app (op ⦋0⦌) (v.app (op ⦋0⦌) x) = x :=
      congrArg (fun f : diagrams (rightCone K) C ⟶ diagrams (rightCone K) C ↦ f.app (op ⦋0⦌) x) hv
    exact (colimitConeObjects_restrict hi _).2 (eqn.symm ▸ hx)
  let down := restrictFullSubcategory b (fun x ↦ (colimitConeObjects_restrict hi x).1)
  let up := restrictFullSubcategory v hc
  have hSection : up ≫ down = 𝟙 _ := by
    apply (cancel_mono (colimitCones K C).ι).1
    simp only [Category.assoc, down, up, restrictFullSubcategory_ι, restrictFullSubcategory_ι_assoc,
      hv, Category.comp_id, Category.id_comp]
  have hNatural : down ≫ colimitConeRestriction K C = colimitConeRestriction J C ≫ a := by
    simp only [down, colimitConeRestriction, restrictFullSubcategory_ι_assoc, Category.assoc,
      b, a, baseRestriction_naturality]
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h₀ hJ ⊢
  intro A B j hj
  refine ⟨fun {f g} sq ↦ ?_⟩
  let liftBase : CommSq (f ≫ up ≫ colimitConeRestriction J C) j a g := ⟨by
    rw [Category.assoc, Category.assoc, ← hNatural, ← Category.assoc up, hSection,
      Category.id_comp, sq.w]⟩
  let : HasLiftingProperty j a := h₀ _ hj
  let lifted : CommSq (f ≫ up) j (colimitConeRestriction J C) liftBase.lift :=
    ⟨(Category.assoc _ _ _).trans liftBase.fac_left.symm⟩
  let : HasLiftingProperty j (colimitConeRestriction J C) := hJ _ hj
  refine ⟨⟨lifted.lift ≫ down, ?_, ?_⟩⟩
  · rw [← Category.assoc, lifted.fac_left, Category.assoc, hSection, Category.comp_id]
  · rw [Category.assoc, hNatural, ← Category.assoc, lifted.fac_right, liftBase.fac_right]

private theorem exists_colimitCompletion {K C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ f : K ⟶ C, ∃ c : rightCone K ⟶ C, simplicialJoinInl K Δ[0] ≫ c = f ∧ IsColimitDiagram c) :
    ∃ s : diagrams K C ⟶ diagrams (rightCone K) C,
      s ≫ restrictAlong (simplicialJoinInl K Δ[0]) C = 𝟙 _ ∧
      IsQuasicategoryLeftAdjoint s (restrictAlong (simplicialJoinInl K Δ[0]) C) ∧
      (∀ x : (diagrams K C) _⦋0⦌, colimitConeObjects K C (HomotopyCategory.mk (s.app (op ⦋0⦌) x))) ∧
      trivialKanFibrations (colimitConeRestriction K C) := by
  let J := smallQuasicategoryReplacement K
  let i : K ⟶ J := smallQuasicategoryReplacementUnit K
  have hi : innerAnodyneExtensions i := innerAnodyneExtensions_smallQuasicategoryReplacementUnit K
  have hRight : IsRightAnodyne i := by
    intro X Y p hp
    let : InnerFibration p := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp).1.innerFibration
    exact hi p (mem_innerFibrations p)
  have hCof := isCofinal_of_isRightAnodyne hRight
  have hColimJ (f : J ⟶ C) : ∃ c : rightCone J ⟶ C,
      simplicialJoinInl J Δ[0] ≫ c = f ∧ IsColimitDiagram c := by
    obtain ⟨c, hc, hcc⟩ := hC (i ≫ f)
    exact exists_colimitDiagram_extension hRight f c hc hcc
  obtain ⟨s, hs, hsAdj, hsVertices⟩ := exists_colimitCompletion_quasicategory hColimJ
  let a := restrictAlong i C
  let b := restrictAlong (rightConeMap i) C
  let r := restrictAlong (simplicialJoinInl K Δ[0]) C
  let t := restrictAlong (simplicialJoinInl J Δ[0]) C
  let : Mono i := inferInstanceAs (Mono (smallQuasicategoryReplacementUnit K))
  have hea : categoricalAnodyneExtensions i := ⟨inferInstance, hi.categoricalEquivalence⟩
  have heb : categoricalAnodyneExtensions (rightConeMap i) := ⟨simplicialJoin_map_mono _ _,
    categoricalEquivalences_simplicialJoin_map hea.2 (categoricalEquivalences.id_mem _)⟩
  have haq : trivialKanFibrations a := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact hea.rlp_pre
  have hbq : trivialKanFibrations b := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact heb.rlp_pre
  obtain ⟨a', ha'⟩ := exists_section_of_trivialKanFibrations haq
  obtain ⟨b', hb'⟩ := exists_section_of_trivialKanFibrations hbq
  have hSquare : b ≫ r = t ≫ a := baseRestriction_naturality i
  have hR : b' ≫ t ≫ a = r := by rw [← hSquare, ← Category.assoc, hb', Category.id_comp]
  let s₀ := a' ≫ s ≫ b
  have hAdj := isQuasicategoryLeftAdjoint_comp a' (s ≫ b) a (b' ≫ t)
    (isQuasicategoryLeftAdjoint_section_trivial haq a' ha')
    (isQuasicategoryLeftAdjoint_comp s b t b' hsAdj
      (isQuasicategoryLeftAdjoint_trivial_section hbq b' hb'))
  rw [Category.assoc b', hR] at hAdj
  refine ⟨s₀, ?_, hAdj, ?_, trivial_colimitRestriction_of_replacement i hCof haq hbq
    (trivial_colimitRestriction_quasicategory hColimJ)⟩
  · change (a' ≫ s ≫ b) ≫ r = 𝟙 _
    rw [Category.assoc, Category.assoc, hSquare, ← Category.assoc s, hs, Category.id_comp, ha']
  · intro x
    exact (colimitConeObjects_restrict hCof _).1 (hsVertices (a'.app (op ⦋0⦌) x))

private def oppositeDiagramsIso (K C : SSet.{u}) : (diagrams K C).op ≅ diagrams K.op C.op := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let : PreservesLimits opFunctor.{u} := opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let := cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor.{u} opEquivalence.toAdjunction
  exact asIso ((expComparison opFunctor.{u} K).app C)

@[reassoc]
private theorem oppositeDiagramsIso_restriction {A B C : SSet.{u}} (i : A ⟶ B) :
    opFunctor.map (restrictAlong i C) ≫ (oppositeDiagramsIso A C).hom =
      (oppositeDiagramsIso B C).hom ≫ restrictAlong (opFunctor.map i) C.op := by
  exact (congr_app (expComparison_whiskerLeft opFunctor i) C).symm

open CartesianMonoidalCategory in
private theorem opProdComparison_eq_id (A B : SSet.{u}) :
    CartesianMonoidalCategory.prodComparison opFunctor A B = 𝟙 (A.op ⊗ B.op) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.prodComparison_fst]
    change CartesianMonoidalCategory.fst A.op B.op = 𝟙 _ ≫ CartesianMonoidalCategory.fst A.op B.op
    rw [Category.id_comp]
  · rw [CartesianMonoidalCategory.prodComparison_snd]
    change CartesianMonoidalCategory.snd A.op B.op = 𝟙 _ ≫ CartesianMonoidalCategory.snd A.op B.op
    rw [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeDiagramsIso_curry {A C : SSet.{u}} (f : A ⟶ C) :
    opFunctor.map (curry' f) ≫ (oppositeDiagramsIso A C).hom = curry' (opFunctor.map f) := by
  apply uncurry_injective
  have h (X Y : SSet.{u}) (g : X ⟶ Y) : A.op ◁ opFunctor.map g = opFunctor.map (A ◁ g) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.whiskerLeft_fst]
      change opFunctor.map (CartesianMonoidalCategory.fst A X) =
        opFunctor.map (A ◁ g) ≫ opFunctor.map (CartesianMonoidalCategory.fst A Y)
      rw [← opFunctor.map_comp, CartesianMonoidalCategory.whiskerLeft_fst]
    · rw [CartesianMonoidalCategory.whiskerLeft_snd]
      change opFunctor.map (CartesianMonoidalCategory.snd A X) ≫ opFunctor.map g =
        opFunctor.map (A ◁ g) ≫ opFunctor.map (CartesianMonoidalCategory.snd A Y)
      rw [← opFunctor.map_comp, ← opFunctor.map_comp, CartesianMonoidalCategory.whiskerLeft_snd]
  have hInv : inv (CartesianMonoidalCategory.prodComparison opFunctor A (diagrams A C)) =
      𝟙 (A.op ⊗ (diagrams A C).op) := by
    apply (cancel_mono (CartesianMonoidalCategory.prodComparison opFunctor A (diagrams A C))).1
    rw [IsIso.inv_hom_id, Category.id_comp]
    exact (opProdComparison_eq_id A (diagrams A C)).symm
  rw [show (oppositeDiagramsIso A C).hom = (expComparison opFunctor A).app C from rfl,
    uncurry_natural_left, uncurry_expComparison, hInv, Category.id_comp,
    h, ← opFunctor.map_comp]
  change opFunctor.map (uncurry (curry' f)) = uncurry (curry' (opFunctor.map f))
  rw [curry', curry', uncurry_curry, uncurry_curry, opFunctor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeDiagramsIso_vertex {A C : SSet.{u}} (f : A ⟶ C) :
    (oppositeDiagramsIso A C).hom.app (op ⦋0⦌)
        (opObjEquiv.symm (functionSpaceVertexEquiv A C f)) =
      functionSpaceVertexEquiv A.op C.op (opFunctor.map f) := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀
  change (oppositeDiagramsIso A C).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (SSet.yonedaEquiv (e.inv ≫ curry' f))) =
    SSet.yonedaEquiv (e.inv ≫ curry' (opFunctor.map f))
  rw [← yonedaEquiv_map_op, ← SSet.yonedaEquiv_comp, opFunctor.map_comp,
    Category.assoc, Category.assoc, oppositeDiagramsIso_curry]
  rw [← Category.assoc, show (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map e.inv = e.inv from
    CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _]

/-- The actual restriction of a limit cone to its original base diagram. -/
@[expose]
def limitConeRestriction (K C : SSet.{u}) :
    (fullSubcategory _ (limitConeObjects K C) : SSet.{u}) ⟶ (ihom K).obj C :=
  (fullSubcategory _ (limitConeObjects K C)).ι ≫ (pre (simplicialJoinInr (Δ[0] : SSet.{u}) K)).app C

private def oppositeConeDiagramsIso (K C : SSet.{u}) : (diagrams (leftCone K) C).op ≅
    diagrams (rightCone K.op) C.op :=
  oppositeDiagramsIso (leftCone K) C ≪≫ restrictionIso (simplicialLeftConeOpIso K).symm C.op

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem oppositeConeDiagramsIso_restriction (K C : SSet.{u}) :
    (oppositeConeDiagramsIso K C).hom ≫ restrictAlong (simplicialJoinInl K.op Δ[0]) C.op =
      opFunctor.map (restrictAlong (simplicialJoinInr Δ[0] K) C) ≫ (oppositeDiagramsIso K C).hom := by
  change (oppositeDiagramsIso (leftCone K) C).hom ≫ restrictAlong (simplicialLeftConeOpIso K).inv C.op ≫
      restrictAlong (simplicialJoinInl K.op Δ[0]) C.op = _
  rw [restrictAlong_comp]
  have eqn : simplicialJoinInl K.op Δ[0] ≫ (simplicialLeftConeOpIso K).inv =
      opFunctor.map (simplicialJoinInr Δ[0] K) := simplicialLeftConeOpIso_inv_diagram K
  rw [eqn]
  exact (oppositeDiagramsIso_restriction (simplicialJoinInr Δ[0] K)).symm

private theorem oppositeConeDiagramsIso_vertex {K C : SSet.{u}} (f : leftCone K ⟶ C) :
    (oppositeConeDiagramsIso K C).hom.app (op ⦋0⦌)
        (opObjEquiv.symm (functionSpaceVertexEquiv (leftCone K) C f)) =
      functionSpaceVertexEquiv (rightCone K.op) C.op (oppositeLimitConeDiagram f) := by
  change (restrictAlong (simplicialLeftConeOpIso K).inv C.op).app (op ⦋0⦌)
      ((oppositeDiagramsIso (leftCone K) C).hom.app (op ⦋0⦌) (opObjEquiv.symm
        (functionSpaceVertexEquiv (leftCone K) C f))) = _
  rw [oppositeDiagramsIso_vertex]
  exact functionSpaceVertexEquiv_pre (simplicialLeftConeOpIso K).inv (opFunctor.map f)

private theorem isLimitCone_iff_opposite {K C : SSet.{u}} (x : (diagrams (leftCone K) C).op _⦋0⦌) :
    oppositeObjectProperty (limitConeObjects K C) (HomotopyCategory.mk x) ↔
      colimitConeObjects K.op C.op (HomotopyCategory.mk
        ((oppositeConeDiagramsIso K C).hom.app (op ⦋0⦌) x)) := by
  obtain ⟨y, rfl⟩ := opObjEquiv.symm.surjective x
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv (leftCone K) C).surjective y
  rw [oppositeObjectProperty_mk, oppositeConeDiagramsIso_vertex]
  exact isLimitDiagram_iff_isColimitDiagram_opposite f

private def oppositeLimitConesIso (K C : SSet.{u}) :
    (fullSubcategory _ (limitConeObjects K C) : SSet.{u}).op ≅ (colimitCones K.op C.op : SSet.{u}) :=
  fullSubcategoryOppositeIso (limitConeObjects K C) ≪≫
    restrictFullSubcategoryIso (oppositeConeDiagramsIso K C) isLimitCone_iff_opposite

private theorem oppositeLimitConesIso_ι (K C : SSet.{u}) :
    (oppositeLimitConesIso K C).hom ≫ (colimitCones K.op C.op).ι =
      opFunctor.map (fullSubcategory _ (limitConeObjects K C)).ι ≫ (oppositeConeDiagramsIso K C).hom := by
  change ((fullSubcategoryOppositeIso (limitConeObjects K C)).hom ≫
      restrictFullSubcategory (oppositeConeDiagramsIso K C).hom (fun x ↦ (isLimitCone_iff_opposite x).1)) ≫ _ = _
  rw [Category.assoc, restrictFullSubcategory_ι, fullSubcategoryOppositeIso_hom_ι_assoc]

private theorem exists_opposite_colimits {K C : SSet.{u}}
    (hC : ∀ f : K ⟶ C, ∃ c : leftCone K ⟶ C, simplicialJoinInr Δ[0] K ≫ c = f ∧ IsLimitDiagram c) :
    ∀ f : K.op ⟶ C.op, ∃ c : rightCone K.op ⟶ C.op,
      simplicialJoinInl K.op Δ[0] ≫ c = f ∧ IsColimitDiagram c := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  intro f
  obtain ⟨c, hc, hlim⟩ := hC (opFunctor.preimage f)
  refine ⟨oppositeLimitConeDiagram c, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hlim⟩
  change simplicialRightConeDiagram.app K.op ≫ (simplicialLeftConeOpIso K).inv ≫ opFunctor.map c = f
  rw [simplicialLeftConeOpIso_inv_diagram_assoc]
  change opFunctor.map (simplicialJoinInr Δ[0] K) ≫ opFunctor.map c = f
  rw [← opFunctor.map_comp, hc, opFunctor.map_preimage]

private theorem trivial_limitConeRestriction {K C : SSet.{u}}
    (h : trivialKanFibrations (colimitConeRestriction K.op C.op)) :
    trivialKanFibrations (limitConeRestriction K C) := by
  have eqn : opFunctor.map (limitConeRestriction K C) ≫ (oppositeDiagramsIso K C).hom =
      (oppositeLimitConesIso K C).hom ≫ colimitConeRestriction K.op C.op := by
    rw [limitConeRestriction, opFunctor.map_comp, Category.assoc, ← oppositeConeDiagramsIso_restriction,
      ← Category.assoc, ← oppositeLimitConesIso_ι, colimitConeRestriction, Category.assoc]
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← rlp_monomorphisms_op_iff]
  apply ((monomorphisms SSet.{u}).rlp.cancel_right_of_respectsIso _ (oppositeDiagramsIso K C).hom).1
  rw [eqn, (monomorphisms SSet.{u}).rlp.cancel_left_of_respectsIso]
  rwa [← trivialKanFibrations_eq_rlp_monomorphisms]

private theorem exists_limitCompletion {K C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ f : K ⟶ C, ∃ c : leftCone K ⟶ C, simplicialJoinInr Δ[0] K ≫ c = f ∧ IsLimitDiagram c) :
    ∃ s : diagrams K C ⟶ diagrams (leftCone K) C,
      s ≫ restrictAlong (simplicialJoinInr Δ[0] K) C = 𝟙 _ ∧
      IsQuasicategoryLeftAdjoint (restrictAlong (simplicialJoinInr Δ[0] K) C) s ∧
      (∀ x : (diagrams K C) _⦋0⦌, limitConeObjects K C (HomotopyCategory.mk (s.app (op ⦋0⦌) x))) ∧
      trivialKanFibrations (limitConeRestriction K C) := by
  let : C.op.Quasicategory := quasicategory_op
  let : (diagrams K C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (diagrams (leftCone K) C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (diagrams K C).op.Quasicategory := quasicategory_op
  let : (diagrams (leftCone K) C).op.Quasicategory := quasicategory_op
  let : (diagrams K.op C.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (diagrams (rightCone K.op) C.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  obtain ⟨t, ht, hAdj, htVert, hTF⟩ := exists_colimitCompletion (exists_opposite_colimits hC)
  let A := oppositeDiagramsIso K C
  let B := oppositeConeDiagramsIso K C
  let t₀ := A.hom ≫ t ≫ B.inv
  let r := restrictAlong (simplicialJoinInr Δ[0] K) C
  let s := opFunctor.preimage t₀
  have hsop : opFunctor.map s = t₀ := opFunctor.map_preimage _
  refine ⟨s, ?_, isQuasicategoryLeftAdjoint_of_op ?_, ?_, trivial_limitConeRestriction hTF⟩
  · apply opFunctor.map_injective
    rw [opFunctor.map_comp, hsop, opFunctor.map_id]
    apply (cancel_mono A.hom).1
    change (A.hom ≫ t ≫ B.inv) ≫ opFunctor.map r ≫ A.hom = 𝟙 _ ≫ A.hom
    rw [Category.assoc, Category.assoc, ← oppositeConeDiagramsIso_restriction,
      Iso.inv_hom_id_assoc, ht, Category.comp_id, Category.id_comp]
  · apply hAdj.of_endpointIso A B
    · rw [hsop]
      dsimp only [t₀]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · exact oppositeConeDiagramsIso_restriction K C
  · intro x
    let y := opObjEquiv.symm (s.app (op ⦋0⦌) x)
    apply (oppositeObjectProperty_mk (limitConeObjects K C) (s.app (op ⦋0⦌) x)).1
    apply (isLimitCone_iff_opposite y).2
    have h : (opFunctor.map s ≫ B.hom) = A.hom ≫ t := by
      rw [hsop]
      dsimp only [t₀]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (opObjEquiv.symm x)
    exact hv.symm ▸ (htVert (A.hom.app (op ⦋0⦌) (opObjEquiv.symm x)))

set_option backward.isDefEq.respectTransparency false in
private theorem colimitConeObjects_isClosed_quasicategory {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory] :
    (colimitConeObjects K C).IsClosedUnderIsomorphisms := by
  let E := ⊤_ SSet.{u}
  let : IsIso (terminal.from E) := isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  let : E.Quasicategory := (quasicategory_iff_categoricalFibrations_terminal_from E).2
    (categoricalFibrations.of_isIso (terminal.from E))
  let g := terminal.from (rightCone K)
  let e := absoluteSectionIso (C := C) g
  let P := pointwiseExtensionObjects (rightConeBaseObjects K) (terminal.from C) g
  have hP : P.IsClosedUnderIsomorphisms := pointwiseExtensionObjects_isClosedUnderIsomorphisms
    _ _ _ ((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance)
  have hback (x : (diagrams (rightCone K) C) _⦋0⦌) :
      P (HomotopyCategory.mk (e.inv.app (op ⦋0⦌) x)) ↔ colimitConeObjects K C (HomotopyCategory.mk x) := by
    have hx := pointwiseExtensionObjects_iff_colimit (K := K) (C := C) (e.inv.app (op ⦋0⦌) x)
    have he : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) x
    change P (HomotopyCategory.mk (e.inv.app (op ⦋0⦌) x)) ↔
      colimitConeObjects K C (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x))) at hx
    rwa [he] at hx
  constructor
  intro x y i hx
  induction x using HomotopyCategory.rec with
  | mk x =>
    induction y using HomotopyCategory.rec with
    | mk y =>
      exact (hback y).1 (hP.of_iso ((mapHomotopyCategory e.inv).mapIso i) ((hback x).2 hx))

set_option backward.isDefEq.respectTransparency false in
private theorem colimitConeObjects_isClosed {K C : SSet.{u}} [C.Quasicategory] :
    (colimitConeObjects K C).IsClosedUnderIsomorphisms := by
  let J := smallQuasicategoryReplacement K
  let i : K ⟶ J := smallQuasicategoryReplacementUnit K
  have hi : innerAnodyneExtensions i := innerAnodyneExtensions_smallQuasicategoryReplacementUnit K
  have hRight : IsRightAnodyne i := by
    intro X Y p hp
    let : InnerFibration p := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp).1.innerFibration
    exact hi p (mem_innerFibrations p)
  let b := restrictAlong (rightConeMap i) C
  have hb : trivialKanFibrations b := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    have hj : categoricalAnodyneExtensions (rightConeMap i) := ⟨simplicialJoin_map_mono _ _,
      categoricalEquivalences_simplicialJoin_map hi.categoricalEquivalence (categoricalEquivalences.id_mem _)⟩
    exact hj.rlp_pre
  obtain ⟨v, hv⟩ := exists_section_of_trivialKanFibrations hb
  have hback (x : (diagrams (rightCone K) C) _⦋0⦌) :
      colimitConeObjects J C (HomotopyCategory.mk (v.app (op ⦋0⦌) x)) ↔
        colimitConeObjects K C (HomotopyCategory.mk x) := by
    have he : b.app (op ⦋0⦌) (v.app (op ⦋0⦌) x) = x :=
      congrArg (fun f : diagrams (rightCone K) C ⟶ diagrams (rightCone K) C ↦ f.app (op ⦋0⦌) x) hv
    have h := colimitConeObjects_restrict (isCofinal_of_isRightAnodyne hRight) (v.app (op ⦋0⦌) x)
    change _ ↔ colimitConeObjects K C (HomotopyCategory.mk (b.app (op ⦋0⦌) (v.app (op ⦋0⦌) x))) at h
    rwa [he] at h
  constructor
  intro x y e hx
  induction x using HomotopyCategory.rec with
  | mk x =>
    induction y using HomotopyCategory.rec with
    | mk y =>
      exact (hback y).1 (colimitConeObjects_isClosed_quasicategory.of_iso
        ((mapHomotopyCategory v).mapIso e) ((hback x).2 hx))

private theorem isomorphic_opVertices {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    Nonempty (HomotopyCategory.mk (opObjEquiv.symm x) ≅ HomotopyCategory.mk (opObjEquiv.symm y)) := by
  obtain ⟨k, hx, hy⟩ := exists_coherentIso_of_isomorphic_vertices e
  let labels : coherentIso.{u}.op _⦋0⦌ → WalkingIso.{u} := fun a ↦ (opObjEquiv a).obj 0
  let g := (coherentIso.homEquivVertices _).symm labels
  let f := opEquivalence.{u}.unitIso.hom.app coherentIso.{u} ≫ opFunctor.map g
  have hf (a : coherentIso.{u} _⦋0⦌) : f.app (op ⦋0⦌) a = opObjEquiv.symm a := by
    apply opObjEquiv.injective
    change g.app (op ⦋0⦌) (opObjEquiv.symm a) = a
    apply nerveEquiv.injective
    exact (congrFun ((coherentIso.homEquivVertices _).apply_symm_apply labels) (opObjEquiv.symm a)).trans
      (congrArg (fun b : coherentIso.{u} _⦋0⦌ ↦ b.obj 0) (Equiv.apply_symm_apply _ _))
  let l := f ≫ opFunctor.map k
  have h₀ : l.app (op ⦋0⦌) coherentIso.x₀ = opObjEquiv.symm x := by
    change (opFunctor.map k).app (op ⦋0⦌) (f.app (op ⦋0⦌) coherentIso.x₀) = _
    rw [hf]
    exact congrArg opObjEquiv.symm hx
  have h₁ : l.app (op ⦋0⦌) coherentIso.x₁ = opObjEquiv.symm y := by
    change (opFunctor.map k).app (op ⦋0⦌) (f.app (op ⦋0⦌) coherentIso.x₁) = _
    rw [hf]
    exact congrArg opObjEquiv.symm hy
  have hi : IsIso (HomotopyCategory.homMk coherentIso.hom.{u}) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩
  exact ⟨eqToIso (congrArg HomotopyCategory.mk h₀).symm ≪≫
    (mapHomotopyCategory l).mapIso (asIso (HomotopyCategory.homMk coherentIso.hom)) ≪≫
    eqToIso (congrArg HomotopyCategory.mk h₁)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem limitConeObjects_isClosed {K C : SSet.{u}} [C.Quasicategory] :
    (limitConeObjects K C).IsClosedUnderIsomorphisms := by
  let : C.op.Quasicategory := quasicategory_op
  let : (diagrams (leftCone K) C).Quasicategory := functorSimplicialSet_quasicategory _ _
  constructor
  intro x y e hx
  induction x using HomotopyCategory.rec with
  | mk x =>
    induction y using HomotopyCategory.rec with
    | mk y =>
      obtain ⟨e'⟩ := isomorphic_opVertices e
      let B := oppositeConeDiagramsIso K C
      have hx' := (isLimitCone_iff_opposite (opObjEquiv.symm x)).1
        ((oppositeObjectProperty_mk (limitConeObjects K C) x).2 hx)
      have hClosed : (colimitConeObjects K.op C.op).IsClosedUnderIsomorphisms :=
        colimitConeObjects_isClosed
      have hy' := hClosed.of_iso ((mapHomotopyCategory B.hom).mapIso e') hx'
      exact (oppositeObjectProperty_mk (limitConeObjects K C) y).1
        ((isLimitCone_iff_opposite (opObjEquiv.symm y)).2 hy')

private theorem fullyFaithful_comp_limitCompletion {X Y Z : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory] (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    at hf hg ⊢
  intro x y
  let a := f.app (op ⦋0⦌) x
  let b := f.app (op ⦋0⦌) y
  let c := g.app (op ⦋0⦌) a
  let d := g.app (op ⦋0⦌) b
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex c d
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y
  let n := LeanFormalizations.Quasicategories.rightMappingSpaceMap g a b
  have hm : categoricalEquivalences m :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan m).2 (hf x y)
  have hn : categoricalEquivalences n :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan n).2 (hg a b)
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
  change HasSimplicialHomotopyInverse (m ≫ n)
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan (m ≫ n)).1
    (categoricalEquivalences.comp_mem _ _ hm hn)

set_option backward.isDefEq.respectTransparency false in
/-- The completion of actual left cones of shape `K`. Literal restriction has a fully faithful
right adjoint whose composite with restriction is strictly the identity. Its corestriction to the full subcategory of limit cones
is a categorical equivalence, and restriction followed by that corestriction is the reflector. -/
theorem exists_fixedShapeLimitCompletion {K C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ f : K ⟶ C, ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      simplicialJoinInr Δ[0] K ≫ c = f ∧ IsLimitDiagram c) :
    let X := (ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj C
    let P := limitConeObjects K C
    let r := (pre (simplicialJoinInr (Δ[0] : SSet.{u}) K)).app C
    ∃ (s : (ihom K).obj C ⟶ X) (q : (ihom K).obj C ⟶ (fullSubcategory X P : SSet.{u})),
      q ≫ (fullSubcategory X P).ι = s ∧
      s ≫ r = 𝟙 _ ∧
      IsQuasicategoryLeftAdjoint r s ∧
      SimplicialMap.IsFullyFaithful s ∧
      SimplicialMap.IsCategoricalEquivalence q ∧
      trivialKanFibrations (limitConeRestriction K C) ∧
      essentialImageProperty s = P ∧
      IsQuasicategoryLeftAdjoint (r ≫ q) (fullSubcategory X P).ι := by
  dsimp
  let X := diagrams (leftCone K) C
  let P := limitConeObjects K C
  let r := restrictAlong (simplicialJoinInr Δ[0] K) C
  let i := (fullSubcategory X P).ι
  let : X.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (diagrams K C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨s, hs, hAdj, hVert, hTF⟩ := exists_limitCompletion hC
  let q : diagrams K C ⟶ (fullSubcategory X P : SSet.{u}) :=
    Subcomplex.lift s (range_le_fullSubcategory_of_vertices P s hVert)
  have hq : q ≫ i = s := Subcomplex.lift_ι _ _
  have hqR : q ≫ limitConeRestriction K C = 𝟙 _ := by
    change q ≫ i ≫ r = 𝟙 _
    rwa [← Category.assoc, hq]
  let : (fullSubcategory X P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  have hRLP : (monomorphisms SSet.{u}).rlp (limitConeRestriction K C) := by
    rwa [← trivialKanFibrations_eq_rlp_monomorphisms]
  have eqv : SimplicialMap.IsCategoricalEquivalence q :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences.of_postcomp q (limitConeRestriction K C)
        (categoricalEquivalence_of_rlp_monomorphisms hRLP)
        (hqR.symm ▸ categoricalEquivalences.id_mem _))
  obtain ⟨hqFF, hqES⟩ := (SimplicialMap.isGeometricEquivalence_iff q).1 eqv
  have hsFF : SimplicialMap.IsFullyFaithful s := hq ▸
    fullyFaithful_comp_limitCompletion q i hqFF (isFullyFaithful_fullSubcategory_ι P)
  have hClosed : P.IsClosedUnderIsomorphisms := limitConeObjects_isClosed
  have hHo : mapHomotopyCategory q ⋙ mapHomotopyCategory i = mapHomotopyCategory s :=
    (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp q i).symm)).trans (congrArg mapHomotopyCategory hq)
  have hImage : essentialImageProperty s = P := by
    funext y
    apply propext
    constructor
    · rintro ⟨z, ⟨e⟩⟩
      induction z using HomotopyCategory.rec with
      | mk z => exact hClosed.of_iso e (hVert z)
    · intro hy
      induction y using HomotopyCategory.rec with
      | mk y =>
        let y' : (fullSubcategory X P : SSet.{u}) _⦋0⦌ :=
          ⟨y, (mem_fullSubcategory_obj_zero P y).2 hy⟩
        change (mapHomotopyCategory q).EssSurj at hqES
        obtain ⟨z, ⟨e⟩⟩ := hqES.mem_essImage (HomotopyCategory.mk y')
        exact ⟨z, ⟨eqToIso (Functor.congr_obj hHo z).symm ≪≫ (mapHomotopyCategory i).mapIso e⟩⟩
  have hLImage : essentialImageProperty (r ≫ s) = P := by
    rw [← hImage]
    funext y
    apply propext
    have hComp := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp r s)
    constructor
    · rintro ⟨z, ⟨e⟩⟩
      exact ⟨(mapHomotopyCategory r).obj z, ⟨eqToIso (Functor.congr_obj hComp z).symm ≪≫ e⟩⟩
    · rintro ⟨z, ⟨e⟩⟩
      have hSR : mapHomotopyCategory s ⋙ mapHomotopyCategory r = 𝟭 _ := by
        exact (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp s r).symm)).trans
          ((congrArg mapHomotopyCategory hs).trans (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)))
      refine ⟨(mapHomotopyCategory s).obj z, ⟨eqToIso (Functor.congr_obj hComp _) ≪≫ ?_⟩⟩
      exact (mapHomotopyCategory s).mapIso (eqToIso (Functor.congr_obj hSR z)) ≪≫ e
  have hLoc : IsLocalizationEndofunctor (r ≫ s) :=
    ⟨diagrams K C, inferInstance, r, s, hAdj, hsFF, NaturallyEquivalent.refl _⟩
  have hReflect := ((localizationUnitCriterion (r ≫ s)).out 1 2).1 hLoc
  have hTransfer (P' : ObjectProperty X.HomotopyCategory) (h : essentialImageProperty (r ≫ s) = P')
      (f : X ⟶ (fullSubcategory X P' : SSet.{u})) (hf : f ≫ (fullSubcategory X P').ι = r ≫ s) :
      IsQuasicategoryLeftAdjoint f (fullSubcategory X P').ι := by
    subst P'
    have hEq : f = toEssentialImage (r ≫ s) :=
      (cancel_mono (essentialImageSubcategory (r ≫ s)).ι).1 (hf.trans (toEssentialImage_ι _).symm)
    exact hEq.symm ▸ hReflect
  exact ⟨s, q, hq, hs, hAdj, hsFF, eqv, hTF, hImage, hTransfer P hLImage (r ≫ q) (by
    rw [Category.assoc, hq])⟩

local notation "mapRight" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

set_option backward.isDefEq.respectTransparency false in
private theorem fullyFaithful_op_of_fullyFaithful {A B : SSet.{u}} {f : A ⟶ B}
    (hf : SimplicialMap.IsFullyFaithful f) :
    SimplicialMap.IsFullyFaithful (opFunctor.map f) := by
  let Q := toSimplicialGeometricHomotopyCategory.{u}
  rw [SimplicialMap.isFullyFaithful_iff Q] at hf ⊢
  intro a b
  obtain ⟨a, rfl⟩ := (opObjEquiv (X := A)).symm.surjective a
  obtain ⟨b, rfl⟩ := (opObjEquiv (X := A)).symm.surjective b
  let m := homotopyHomMap (opFunctor.map f)
    (x := opObjEquiv.symm a) (y := opObjEquiv.symm b)
    (x' := opObjEquiv.symm (f.app _ a)) (y' := opObjEquiv.symm (f.app _ b)) rfl rfl
  let j := (geometricHomOppositeIso (f.app _ b) (f.app _ a)).hom
  have : IsIso (homotopyHomMap f (x := b) (y := a) rfl rfl) := hf b a
  have : IsIso (m ≫ j) := by
    have he : m ≫ j = (geometricHomOppositeIso b a).hom ≫ homotopyHomMap f rfl rfl :=
      geometricHomOppositeIso_naturality f b a
    exact he.symm ▸ (inferInstance : IsIso
      ((geometricHomOppositeIso b a).hom ≫ homotopyHomMap f rfl rfl))
  exact IsIso.of_isIso_comp_right m j

private theorem isomorphic_of_opVertices {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (e : HomotopyCategory.mk (opObjEquiv.symm x) ≅ HomotopyCategory.mk (opObjEquiv.symm y)) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨e'⟩ := isomorphic_opVertices e
  let f := (opFunctorCompOpFunctorIso.app X).hom
  have hx : (mapHomotopyCategory f).obj
      (HomotopyCategory.mk (opObjEquiv.symm (opObjEquiv.symm x))) =
      HomotopyCategory.mk x := rfl
  have hy : (mapHomotopyCategory f).obj
      (HomotopyCategory.mk (opObjEquiv.symm (opObjEquiv.symm y))) =
      HomotopyCategory.mk y := rfl
  exact ⟨eqToIso hx.symm ≪≫ (mapHomotopyCategory f).mapIso e' ≪≫ eqToIso hy⟩

private theorem essentialImageProperty_op {X : SSet.{u}} [X.Quasicategory]
    (f : X ⟶ X) (P : ObjectProperty X.HomotopyCategory) (hP : essentialImageProperty f = P) :
    essentialImageProperty (opFunctor.map f) = oppositeObjectProperty P := by
  let : X.op.Quasicategory := quasicategory_op
  funext y
  apply propext
  induction y using HomotopyCategory.rec with
  | mk y =>
    obtain ⟨y₀, rfl⟩ := opObjEquiv.symm.surjective y
    rw [oppositeObjectProperty_mk, ← hP]
    constructor
    · rintro ⟨z, ⟨e⟩⟩
      induction z using HomotopyCategory.rec with
      | mk z =>
        obtain ⟨z₀, rfl⟩ := opObjEquiv.symm.surjective z
        have hsrc : (mapHomotopyCategory (opFunctor.map f)).obj
            (HomotopyCategory.mk (opObjEquiv.symm z₀)) =
            HomotopyCategory.mk (opObjEquiv.symm (f.app (op ⦋0⦌) z₀)) := rfl
        obtain ⟨e'⟩ := isomorphic_of_opVertices (eqToIso hsrc.symm ≪≫ e)
        exact ⟨HomotopyCategory.mk z₀, ⟨e'⟩⟩
    · rintro ⟨z, ⟨e⟩⟩
      induction z using HomotopyCategory.rec with
      | mk z =>
        have hsrc : (mapHomotopyCategory f).obj (HomotopyCategory.mk z) =
            HomotopyCategory.mk (f.app (op ⦋0⦌) z) := rfl
        obtain ⟨e'⟩ := isomorphic_opVertices (eqToIso hsrc.symm ≪≫ e)
        exact ⟨HomotopyCategory.mk (opObjEquiv.symm z), ⟨e'⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The completion of actual right cones of shape `K`. Literal restriction has a fully faithful
left adjoint whose composite with restriction is strictly the identity. Its corestriction to the
full subcategory of colimit cones is a categorical equivalence, and the inclusion of colimit cones
is left adjoint to restriction followed by that corestriction. -/
theorem exists_fixedShapeColimitCompletion {K C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ f : K ⟶ C, ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K Δ[0] ≫ c = f ∧ IsColimitDiagram c) :
    let X := (ihom (simplicialJoin K (Δ[0] : SSet.{u}))).obj C
    let P := colimitConeObjects K C
    let r := (pre (simplicialJoinInl K (Δ[0] : SSet.{u}))).app C
    ∃ (s : (ihom K).obj C ⟶ X) (q : (ihom K).obj C ⟶ (fullSubcategory X P : SSet.{u})),
      q ≫ (fullSubcategory X P).ι = s ∧
      s ≫ r = 𝟙 _ ∧
      IsQuasicategoryLeftAdjoint s r ∧
      SimplicialMap.IsFullyFaithful s ∧
      SimplicialMap.IsCategoricalEquivalence q ∧
      trivialKanFibrations (colimitConeRestriction K C) ∧
      essentialImageProperty s = P ∧
      IsQuasicategoryLeftAdjoint (fullSubcategory X P).ι (r ≫ q) := by
  dsimp
  let X := diagrams (rightCone K) C
  let P := colimitConeObjects K C
  let r := restrictAlong (simplicialJoinInl K Δ[0]) C
  let i := (fullSubcategory X P).ι
  let : X.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (diagrams K C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨s, hs, hAdj, hVert, hTF⟩ := exists_colimitCompletion hC
  let q : diagrams K C ⟶ (fullSubcategory X P : SSet.{u}) :=
    Subcomplex.lift s (range_le_fullSubcategory_of_vertices P s hVert)
  have hq : q ≫ i = s := Subcomplex.lift_ι _ _
  have hqR : q ≫ colimitConeRestriction K C = 𝟙 _ := by
    change q ≫ i ≫ r = 𝟙 _
    rwa [← Category.assoc, hq]
  let : (fullSubcategory X P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  have hRLP : (monomorphisms SSet.{u}).rlp (colimitConeRestriction K C) := by
    rwa [← trivialKanFibrations_eq_rlp_monomorphisms]
  have eqv : SimplicialMap.IsCategoricalEquivalence q :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences.of_postcomp q (colimitConeRestriction K C)
        (categoricalEquivalence_of_rlp_monomorphisms hRLP)
        (hqR.symm ▸ categoricalEquivalences.id_mem _))
  obtain ⟨hqFF, hqES⟩ := (SimplicialMap.isGeometricEquivalence_iff q).1 eqv
  have hsFF : SimplicialMap.IsFullyFaithful s := hq ▸
    fullyFaithful_comp_limitCompletion q i hqFF (isFullyFaithful_fullSubcategory_ι P)
  have hClosed : P.IsClosedUnderIsomorphisms := colimitConeObjects_isClosed
  have hHo : mapHomotopyCategory q ⋙ mapHomotopyCategory i = mapHomotopyCategory s :=
    (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp q i).symm)).trans (congrArg mapHomotopyCategory hq)
  have hImage : essentialImageProperty s = P := by
    funext y
    apply propext
    constructor
    · rintro ⟨z, ⟨e⟩⟩
      induction z using HomotopyCategory.rec with
      | mk z => exact hClosed.of_iso e (hVert z)
    · intro hy
      induction y using HomotopyCategory.rec with
      | mk y =>
        let y' : (fullSubcategory X P : SSet.{u}) _⦋0⦌ :=
          ⟨y, (mem_fullSubcategory_obj_zero P y).2 hy⟩
        change (mapHomotopyCategory q).EssSurj at hqES
        obtain ⟨z, ⟨e⟩⟩ := hqES.mem_essImage (HomotopyCategory.mk y')
        exact ⟨z, ⟨eqToIso (Functor.congr_obj hHo z).symm ≪≫ (mapHomotopyCategory i).mapIso e⟩⟩
  have hLImage : essentialImageProperty (r ≫ s) = P := by
    rw [← hImage]
    funext y
    apply propext
    have hComp := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp r s)
    constructor
    · rintro ⟨z, ⟨e⟩⟩
      exact ⟨(mapHomotopyCategory r).obj z, ⟨eqToIso (Functor.congr_obj hComp z).symm ≪≫ e⟩⟩
    · rintro ⟨z, ⟨e⟩⟩
      have hSR : mapHomotopyCategory s ⋙ mapHomotopyCategory r = 𝟭 _ := by
        exact (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp s r).symm)).trans
          ((congrArg mapHomotopyCategory hs).trans (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)))
      refine ⟨(mapHomotopyCategory s).obj z, ⟨eqToIso (Functor.congr_obj hComp _) ≪≫ ?_⟩⟩
      exact (mapHomotopyCategory s).mapIso (eqToIso (Functor.congr_obj hSR z)) ≪≫ e
  let : X.op.Quasicategory := quasicategory_op
  let : (diagrams K C).op.Quasicategory := quasicategory_op
  let : (fullSubcategory X P : SSet.{u}).op.Quasicategory := quasicategory_op
  let Lop : X.op ⟶ X.op := opFunctor.map (r ≫ s)
  have hLopEq : opFunctor.map r ≫ opFunctor.map s = Lop := (opFunctor.map_comp r s).symm
  have hLoc : IsLocalizationEndofunctor Lop :=
    ⟨(diagrams K C).op, inferInstance, opFunctor.map r, opFunctor.map s,
      hAdj.op, fullyFaithful_op_of_fullyFaithful hsFF, hLopEq ▸ NaturallyEquivalent.refl _⟩
  have hReflect := ((localizationUnitCriterion Lop).out 1 2).1 hLoc
  have hLopImage : essentialImageProperty Lop = oppositeObjectProperty P :=
    essentialImageProperty_op (r ≫ s) P hLImage
  have hTransfer (P' : ObjectProperty X.op.HomotopyCategory)
      (h : essentialImageProperty Lop = P')
      (f : X.op ⟶ (fullSubcategory X.op P' : SSet.{u}))
      (hf : f ≫ (fullSubcategory X.op P').ι = Lop) :
      IsQuasicategoryLeftAdjoint f (fullSubcategory X.op P').ι := by
    subst P'
    have hEq : f = toEssentialImage Lop :=
      (cancel_mono (essentialImageSubcategory Lop).ι).1 (hf.trans (toEssentialImage_ι _).symm)
    exact hEq.symm ▸ hReflect
  have hAdjOpSub : IsQuasicategoryLeftAdjoint
      (opFunctor.map (r ≫ q) ≫ (fullSubcategoryOppositeIso P).hom)
      (fullSubcategory X.op (oppositeObjectProperty P)).ι :=
    hTransfer (oppositeObjectProperty P) hLopImage _ (by
      rw [Category.assoc, fullSubcategoryOppositeIso_hom_ι, ← opFunctor.map_comp,
        Category.assoc, hq])
  have hAdjOp : IsQuasicategoryLeftAdjoint (opFunctor.map (r ≫ q)) (opFunctor.map i) :=
    hAdjOpSub.of_endpointIso (Iso.refl X.op) (fullSubcategoryOppositeIso P)
      (by rw [Iso.refl_hom]; exact Category.id_comp _)
      (by rw [fullSubcategoryOppositeIso_hom_ι, Iso.refl_hom]; exact (Category.comp_id _).symm)
  exact ⟨s, q, hq, hs, hAdj, hsFF, eqv, hTF, hImage, isQuasicategoryLeftAdjoint_of_op hAdjOp⟩

private theorem isIso_rightMappingSpaceMap_in_homotopyCategory {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} (hf : SimplicialMap.IsFullyFaithful f)
    (a b : A _⦋0⦌) : IsIso (toKanHomotopyCategory.map (mapRight f a b)) := by
  let := rightMappingSpace_kanComplex a b
  let := rightMappingSpace_kanComplex (f.app (op ⦋0⦌) a) (f.app (op ⦋0⦌) b)
  have hi := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).1 hf a b
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hi)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem degenerateUnit_isUnit {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ A} (hfg : f ≫ g = 𝟙 A)
    (hf : SimplicialMap.IsFullyFaithful (opFunctor.map f))
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    (δ : AdjunctionUnitTransformation f g)
    (hδ : δ.h = CartesianMonoidalCategory.fst A Δ[1]) : δ.IsUnit := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  -- On vertices in the image of the left adjoint, the right functor's map
  -- is inverse to the fully faithful left functor's map.
  have hmap (x z : A _⦋0⦌) : IsIso (toKanHomotopyCategory.map (mapRight (opFunctor.map g)
      (opObjEquiv.symm (f.app (op ⦋0⦌) z)) (opObjEquiv.symm (f.app (op ⦋0⦌) x)))) := by
    let m := mapRight (opFunctor.map f) (opObjEquiv.symm z) (opObjEquiv.symm x)
    have : IsIso (toKanHomotopyCategory.map m) := isIso_rightMappingSpaceMap_in_homotopyCategory hf _ _
    let n := mapRight (opFunctor.map g)
      (opObjEquiv.symm (f.app (op ⦋0⦌) z)) (opObjEquiv.symm (f.app (op ⦋0⦌) x))
    have hcomp : m ≫ n = mapRight
        (opFunctor.map f ≫ opFunctor.map g) (opObjEquiv.symm z) (opObjEquiv.symm x) :=
      (rightMappingSpaceMap_comp (opFunctor.map f) (opFunctor.map g)
        (opObjEquiv.symm z) (opObjEquiv.symm x)).symm
    have hid (k : A.op ⟶ A.op) (hk : k = 𝟙 _) : IsIso (toKanHomotopyCategory.map
        (mapRight k (opObjEquiv.symm z) (opObjEquiv.symm x))) := by
      subst k
      rw [rightMappingSpaceMap_id, CategoryTheory.Functor.map_id]
      infer_instance
    have : IsIso (toKanHomotopyCategory.map m ≫ toKanHomotopyCategory.map n) := by
      rw [← Functor.map_comp, hcomp]
      exact hid _ (by rw [← opFunctor.map_comp, hfg, opFunctor.map_id])
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map m) (toKanHomotopyCategory.map n)
  have hvertex (z : A _⦋0⦌) : (f ≫ g).app (op ⦋0⦌) z = z :=
    congrArg (fun k : A ⟶ A ↦ k.app (op ⦋0⦌) z) hfg
  -- Test the old unit against the image of each vertex. The strict section
  -- equation identifies the starting vertex of the resulting postcomposition.
  have hpost (x z : A _⦋0⦌) : IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose
      (opObjEquiv.symm z) (opEdge (η.component x)))) := by
    have hi := hη x (f.app (op ⦋0⦌) z)
    rw [AdjunctionUnitTransformation.mappingSpaceComparison, Functor.map_comp] at hi
    have := hmap x z
    rw [isIso_comp_left_iff] at hi
    have hh := hi
    change IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose
      (opObjEquiv.symm ((f ≫ g).app (op ⦋0⦌) z)) (opEdge (η.component x)))) at hh
    rwa [hvertex] at hh
  have hδPost (k : A ⟶ A) (hk : k = 𝟙 A) (δ : SSet.Homotopy (𝟙 A) k)
      (hδ : δ.h = CartesianMonoidalCategory.fst A Δ[1]) (x z : A _⦋0⦌) :
      IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose (opObjEquiv.symm z)
        (opEdge (Edge.ofSimplicialObjectHomotopy δ.toSimplicialObjectHomotopy x)))) := by
    subst k
    have he : opEdge (Edge.ofSimplicialObjectHomotopy δ.toSimplicialObjectHomotopy x) =
        Edge.id (opObjEquiv.symm x) := by
      rw [← opEdge_id]
      congr 1
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      rw [simplicialHomotopy_component_yoneda, hδ, CartesianMonoidalCategory.lift_fst]
      change (SSet.const x : (Δ[1] : SSet.{u}) ⟶ A) = SSet.yonedaEquiv.symm (A.σ 0 x)
      rw [← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      rfl
    rw [he]
    have hid := rightMappingSpacePostcompose_id_in_homotopyCategory
      (opObjEquiv.symm z) (opObjEquiv.symm x)
    rw [hid]
    exact (Iso.refl _).isIso_hom
  intro x y
  have hi := hη x y
  rw [AdjunctionUnitTransformation.mappingSpaceComparison, Functor.map_comp] at hi
  have := hpost x (g.app (op ⦋0⦌) y)
  rw [isIso_comp_right_iff] at hi
  rw [AdjunctionUnitTransformation.mappingSpaceComparison, Functor.map_comp]
  have hDegenerate : IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose
      (opObjEquiv.symm (g.app (op ⦋0⦌) y)) (opEdge (δ.component x)))) :=
    hδPost _ hfg δ hδ x (g.app (op ⦋0⦌) y)
  exact (isIso_comp_right_iff _ _).2 hi

/-- A fully faithful right adjoint that strictly sections its left adjoint has a
strict identity counit. The unit criterion on the opposite certifies the
degenerate cylinder as a counit for the given maps. In particular, this applies
to the section and restriction returned by `exists_fixedShapeLimitCompletion`. -/
theorem strictCounit_of_fullyFaithful_section {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {r : X ⟶ Y} {s : Y ⟶ X} (hs : s ≫ r = 𝟙 Y)
    (hAdj : IsQuasicategoryLeftAdjoint r s) (hFF : SimplicialMap.IsFullyFaithful s) :
    ∃ η : AdjunctionUnitTransformation (opFunctor.map s) (opFunctor.map r),
      η.opCounit.h = CartesianMonoidalCategory.fst Y Δ[1] ∧
      (letI : Y.op.Quasicategory := quasicategory_op; η.IsUnit) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  have hsOp : opFunctor.map s ≫ opFunctor.map r = 𝟙 Y.op := by
    rw [← opFunctor.map_comp, hs, opFunctor.map_id]
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  let δ : AdjunctionUnitTransformation (opFunctor.map s) (opFunctor.map r) :=
    { h := CartesianMonoidalCategory.fst Y.op Δ[1]
      h₀ := SSet.ι₀_fst _
      h₁ := (SSet.ι₁_fst _).trans hsOp.symm
      rel := ((SSet.Subcomplex.isInitialBot (X := Y.op)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  refine ⟨δ, ?_, degenerateUnit_isUnit hsOp
    (fullyFaithful_op_of_fullyFaithful (fullyFaithful_op_of_fullyFaithful hFF)) η hη δ rfl⟩
  change reverseCylinder (CartesianMonoidalCategory.fst Y.op Δ[1]) = _
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  rfl

end

end HigherToposTheory
