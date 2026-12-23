module

public import HigherToposTheory.Chapter5.CompactPresheaves
public import HigherToposTheory.Chapter5.IndEquivalenceCriterion
public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories

import LeanFormalizations.Quasicategories.KanHomotopyCategory
import all HigherToposTheory.Chapter5.IdempotentCompletion
import HigherToposTheory.Chapter5.IndDensityClassifierComparison
import all HigherToposTheory.Chapter5.PrintedPresheafSmallSlices

/-!
# Compact Ind-objects and idempotent completion

[HTT Lemma 5.4.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=442).
Compactness factors the identity of an Ind-object through an actual leg of
its Yoneda density cone.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff Idem KanHomotopyCategory)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem isSmallKappaCompact_const_iff_isKappaCompactVertex {D : SSet.{w}}
    [D.Quasicategory] (x : D _⦋0⦌) (κ : Cardinal.{v}) :
    IsSmallKappaCompact.{w, v, u} (SSet.const x) κ ↔ IsKappaCompactVertex.{u, v, w} κ x := by
  constructor
  · intro h I hsmall hI c hc
    let : I.Quasicategory := hI.1
    exact (isColimitDiagram_corepresentingSpaces_iff (SSet.const x) c).1 (h hI c hc)
  · intro h I hsmall hI c hc
    let : I.Quasicategory := hI.1
    exact (isColimitDiagram_corepresentingSpaces_iff (SSet.const x) c).2 (h hI c hc)

open LeanFormalizations.Quasicategories (simplicialJoinStdIso) in
set_option backward.isDefEq.respectTransparency false in
/-- The maps in each simplicial degree between two printed presheaves are
small in the universe of the original base. Their two restrictions fix all
vertices of the uncurried diagram. -/
private theorem small_rightMappingSpace_printedPresheaves {A : SSet.{u}}
    (x y : (printedPresheaves A) _⦋0⦌) :
    FunctorToTypes.Small.{u} (LeanFormalizations.Quasicategories.rightMappingSpace x y) := by
  rintro ⟨⟨n⟩⟩
  let I := (Δ[n] : SSet.{u + 1})
  let K := simplicialRightCone I
  let O := (SSet.uliftFunctor.{u + 1, u}).obj A.op
  let Q := {c : K ⟶ printedPresheaves A //
    simplicialRightConeDiagram.app I ≫ c = SSet.const x ∧
    simplicialRightConePoint.app I ≫ c = SSet.const y}
  let e : (LeanFormalizations.Quasicategories.rightMappingSpace x y) _⦋n⦌ ≃ Q :=
    SSet.yonedaEquiv.symm.trans (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv I x y)
  suffices hQ : Small.{u} Q from small_of_injective e.injective
  by_cases hQ : Nonempty Q
  · let c₀ := Classical.choice hQ
    let : FunctorToTypes.Small.{u} O := fun d ↦
      small_of_injective (ULift.down_injective : Function.Injective
        (ULift.down : ULift.{u+1} (A.op.obj d) → A.op.obj d))
    let : FunctorToTypes.Small.{u} K := fun d ↦ small_of_injective
      (((simplicialJoinStdIso.{u + 1} n 0).app d).toEquiv.injective)
    let : FunctorToTypes.Small.{u} (O ⊗ K) := fun d ↦ inferInstanceAs (Small.{u} (O.obj d × K.obj d))
    have hc (c : Q) (t : K _⦋0⦌) : c.val.app (op ⦋0⦌) t = c₀.val.app (op ⦋0⦌) t := by
      rcases simplicialJoin_vertex_mem_range I (Δ[0] : SSet.{u + 1}) t with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · exact ConcreteCategory.congr_hom (congr_app (c.property.1.trans c₀.property.1.symm) (op ⦋0⦌)) z
      · exact ConcreteCategory.congr_hom (congr_app (c.property.2.trans c₀.property.2.symm) (op ⦋0⦌)) z
    let v : (O ⊗ K) _⦋0⦌ → spaces.{u} _⦋0⦌ := (uncurry c₀.val).app (op ⦋0⦌)
    let := small_maps_to_spaces_fixed_vertices v
    let encode (c : Q) : {g : O ⊗ K ⟶ spaces.{u} // ∀ t : (O ⊗ K) _⦋0⦌, g.app (op ⦋0⦌) t = v t} :=
      ⟨uncurry c.val, fun ⟨s, t⟩ ↦ by
        change (uncurry c.val).app (op ⦋0⦌) (s,t) = (uncurry c₀.val).app (op ⦋0⦌) (s,t)
        rw [uncurry_app_vertex, uncurry_app_vertex, hc]⟩
    exact small_of_injective (f := encode) fun _ _ h ↦ Subtype.ext (uncurry_injective (congrArg Subtype.val h))
  · let : IsEmpty Q := not_nonempty_iff.mp hQ
    exact small_of_injective (f := fun _ : Q ↦ PUnit.unit) fun q _ _ ↦ isEmptyElim q

variable (C : SSet.{u}) [C.Quasicategory]

/-- The full subcategory of the literal Ind-category on the compact vertices. -/
abbrev compactIndObjects (κ : Cardinal.{v}) : (indObjects C κ : SSet.{u + 1}).Subcomplex :=
  fullSubcategory (indObjects C κ : SSet.{u + 1})
    (fun z ↦ IsKappaCompactVertex.{u, v, u + 1} κ (HomotopyCategory.objEquiv z))

set_option backward.isDefEq.respectTransparency false in
/-- The actual Yoneda embedding restricted to the full subcategory of compact Ind-objects. -/
def printedCompactIndYoneda {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ (compactIndObjects C κ : SSet.{u + 1}) :=
  Subcomplex.lift (printedIndYoneda C hκ)
    (range_le_fullSubcategory_of_vertices _ _ fun a ↦ printedIndYoneda_compactVertex hκ a.down)

@[reassoc (attr := simp)]
theorem printedCompactIndYoneda_ι {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    printedCompactIndYoneda C hκ ≫ (compactIndObjects C κ).ι = printedIndYoneda C hκ :=
  Subcomplex.lift_ι _ _

/-- The compact Yoneda map is fully faithful, as is the original Ind-Yoneda map. -/
theorem printedCompactIndYoneda_isFullyFaithful {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    SimplicialMap.IsFullyFaithful (printedCompactIndYoneda C hκ) := by
  let : ((SSet.uliftFunctor.{u+1, u}).obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let f := printedCompactIndYoneda C hκ
  let j := (compactIndObjects C κ).ι
  have hfj : SimplicialMap.IsFullyFaithful (f ≫ j) :=
    (printedCompactIndYoneda_ι C hκ).symm ▸ printedIndYoneda_isFullyFaithful C hκ
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro x y
  let f₁ := LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y
  let j₁ := LeanFormalizations.Quasicategories.rightMappingSpaceMap j
    (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  have : IsIso j₁ := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  have h := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1 hfj x y
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at h
  let U : KanHomotopyCategory.{u+1} := ⟨_, LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y⟩
  let V : KanHomotopyCategory.{u+1} := ⟨_, LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (f.app _ x) (f.app _ y)⟩
  let W : KanHomotopyCategory.{u+1} := ⟨_, LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (j.app _ (f.app _ x)) (j.app _ (f.app _ y))⟩
  let a := KanHomotopyCategory.classOf (X := U) (Y := V) f₁
  let b := KanHomotopyCategory.classOf (X := V) (Y := W) j₁
  let : IsIso b := ⟨⟨KanHomotopyCategory.classOf (inv j₁),
    by rw [← KanHomotopyCategory.classOf_comp, IsIso.hom_inv_id, KanHomotopyCategory.classOf_id],
    by rw [← KanHomotopyCategory.classOf_comp, IsIso.inv_hom_id, KanHomotopyCategory.classOf_id]⟩⟩
  have : IsIso (a ≫ b) := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 h
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := V) f₁).1
    (IsIso.of_isIso_comp_right a b)

set_option backward.isDefEq.respectTransparency false in
/-- The identity of a compact vertex factors through a specified leg of
its literal small Yoneda density cone in Ind. -/
theorem exists_printedIndDensityLeg_retract {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (x : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) (hx : IsKappaCompactVertex.{u, v, u + 1} κ x) :
    let K := printedYonedaDensityIndex C x.val
    let d := PointwiseKanExtension.linkProjection (printedYonedaEmbedding C)
      (SSet.const x.val : Δ[0] ⟶ printedPresheaves C)
    ∃ (c : simplicialRightCone K ⟶ (indObjects C κ : SSet.{u + 1})),
      c ≫ (indObjects C κ).ι = printedYonedaDensityCone C x.val ∧
      simplicialRightConeDiagram.app K ≫ c = d ≫ printedIndYoneda C hκ ∧
      IsColimitDiagram c ∧ colimitConeApex c = x ∧
      ∃ (a : K _⦋0⦌) (s : (indObjects C κ : SSet.{u + 1}).Edge
          (colimitConeApex c) ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) a)),
        HomotopyCategory.homMk s ≫ HomotopyCategory.homMk (rightConeLegEdge c a) = 𝟙 _ := by
  let K := printedYonedaDensityIndex C x.val
  let d := PointwiseKanExtension.linkProjection (printedYonedaEmbedding C)
    (SSet.const x.val : Δ[0] ⟶ printedPresheaves C)
  obtain ⟨c, hι, hbase, hcol, hpoint⟩ := exists_indYonedaPresentation_lift hκ x d
    (printedYonedaDensityCone C x.val) (printedYonedaDensityCone_diagram C x.val)
    (isColimitDiagram_printedYonedaDensityCone C x.val) (by
      change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ printedYonedaDensityCone C x.val) = x.val
      rw [printedYonedaDensityCone_apex, SSet.yonedaEquiv_const])
  let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C x.val
  have hK : IsKappaFiltered K κ :=
    IsIndObject.isKappaFiltered_printedYonedaDensityIndex
      ((mem_indObjects_obj_zero C κ x.val).1 x.property)
  have hf : IsSmallKappaCompact.{u + 1, v, u} (SSet.const x) κ :=
    (isSmallKappaCompact_const_iff_isKappaCompactVertex x κ).2 hx
  have hf' : IsSmallKappaCompact.{u + 1, v, u}
      (SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))) κ := by
    change IsSmallKappaCompact.{u + 1, v, u} (SSet.const (colimitConeApex c)) κ
    rw [hpoint]
    exact hf
  exact ⟨c, hι, hbase, hcol, hpoint, exists_factor_identity_of_isSmallKappaCompact hK c hcol hf'⟩

omit [C.Quasicategory] in
private theorem compactIndObjects_closedUnderRetracts {κ : Cardinal.{v}}
    {x y : (indObjects C κ : SSet.{u + 1}) _⦋0⦌} (r : Retract (HomotopyCategory.mk x) (HomotopyCategory.mk y))
    (hy : IsKappaCompactVertex.{u, v, u + 1} κ y) : IsKappaCompactVertex.{u, v, u + 1} κ x := by
  exact (isSmallKappaCompact_const_iff_isKappaCompactVertex x κ).1
    (isSmallKappaCompact_of_retract r ((isSmallKappaCompact_const_iff_isKappaCompactVertex y κ).2 hy))

set_option backward.isDefEq.respectTransparency false in
/-- Each compact Ind-vertex is a retract of an image of the original Yoneda map. -/
theorem exists_retract_printedIndYonedaVertex {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (x : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) (hx : IsKappaCompactVertex.{u, v, u + 1} κ x) :
    ∃ a : C _⦋0⦌, Nonempty (Retract (HomotopyCategory.mk x)
      (HomotopyCategory.mk (printedIndYonedaVertex hκ a))) := by
  obtain ⟨c, _, hbase, _, hapex, a, s, hs⟩ := exists_printedIndDensityLeg_retract C hκ x hx
  let d := PointwiseKanExtension.linkProjection (printedYonedaEmbedding C)
    (SSet.const x.val : Δ[0] ⟶ printedPresheaves C)
  let y := d.app (op ⦋0⦌) a
  have hy : (simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) a = printedIndYonedaVertex hκ y.down := by
    rw [hbase]
    rfl
  let r : Retract (HomotopyCategory.mk (colimitConeApex c))
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) a)) :=
    ⟨HomotopyCategory.homMk s, HomotopyCategory.homMk (rightConeLegEdge c a), hs⟩
  exact ⟨y.down, ⟨hapex ▸ hy ▸ r⟩⟩

/-- The image of an original vertex in the full compact Ind-subcategory. -/
abbrev printedCompactIndYonedaVertex {κ : Cardinal.{v}} (hκ : κ.IsRegular) (a : C _⦋0⦌) :
    (compactIndObjects C κ : SSet.{u + 1}) _⦋0⦌ :=
  (printedCompactIndYoneda C hκ).app (op ⦋0⦌)
    (show ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ from ULift.up a)

set_option backward.isDefEq.respectTransparency false in
/-- Retract density on the compact target keeps the original Yoneda comparison. -/
theorem exists_retract_printedCompactIndYonedaVertex {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (x : (compactIndObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    ∃ a : C _⦋0⦌, Nonempty (Retract (HomotopyCategory.mk x)
      (HomotopyCategory.mk (printedCompactIndYonedaVertex C hκ a))) := by
  let j := (compactIndObjects C κ).ι
  let H := SSet.mapHomotopyCategory j
  obtain ⟨a, ⟨r⟩⟩ := exists_retract_printedIndYonedaVertex C hκ x.val
    ((mem_fullSubcategory_obj_zero _ _).1 x.property)
  let b := printedCompactIndYonedaVertex C hκ a
  let a' : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ := ULift.up a
  have hb : j.app (op ⦋0⦌) b = printedIndYonedaVertex hκ a :=
    ConcreteCategory.congr_hom (congr_app (printedCompactIndYoneda_ι C hκ) (op ⦋0⦌)) a'
  have rr : Retract (H.obj (HomotopyCategory.mk x)) (H.obj (HomotopyCategory.mk b)) := by
    change Retract (HomotopyCategory.mk x.val) (HomotopyCategory.mk (j.app _ b))
    rw [hb]
    exact r
  have hh : Nonempty H.FullyFaithful := (isFullyFaithful_fullSubcategory_ι _).ordinary
  obtain ⟨hff⟩ := hh
  refine ⟨a, ⟨⟨hff.preimage rr.i, hff.preimage rr.r, hff.map_injective ?_⟩⟩⟩
  rw [H.map_comp, hff.map_preimage, hff.map_preimage, rr.retract]
  exact (H.map_id _).symm

omit [C.Quasicategory] in
private theorem isIdempotentComplete_compactIndObjects {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    [C.Quasicategory] : IsIdempotentComplete (compactIndObjects C κ : SSet.{u+1}) := by
  let D := (indObjects C κ : SSet.{u + 1})
  let P : ObjectProperty D.HomotopyCategory :=
    fun z ↦ IsKappaCompactVertex.{u, v, u + 1} κ (HomotopyCategory.objEquiv z)
  let : P.IsStableUnderRetracts := ⟨fun {x y} r hy ↦ by
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    exact compactIndObjects_closedUnderRetracts C r hy⟩
  suffices hD : IsIdempotentComplete D from hD.fullSubcategory P
  intro F
  let : FunctorToTypes.Small.{u} (Idem : SSet.{u+1}) := small_idem.{u}
  exact (idempotent_extends_iff_hasColimit F).2
    (admitsSmallKappaFilteredColimits_ind (C := C) κ (isKappaFiltered_idem hκ) F)

/-- The literal Yoneda corestriction is an idempotent completion. -/
theorem printedCompactIndYoneda_isIdempotentCompletion {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsIdempotentCompletion (printedCompactIndYoneda C hκ) := by
  refine ⟨printedCompactIndYoneda_isFullyFaithful C hκ, isIdempotentComplete_compactIndObjects C hκ,
    fun x ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_retract_printedCompactIndYonedaVertex C hκ x
  exact ⟨ULift.up a, ha⟩

set_option backward.isDefEq.respectTransparency false in
omit [C.Quasicategory] in
/-- Right mapping spaces in the original Ind-category are degreewise small
in the presheaf value universe. -/
theorem small_rightMappingSpace_indObjects (κ : Cardinal.{v})
    (x y : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    FunctorToTypes.Small.{u} (rightMappingSpace x y) := by
  let g := (indObjects C κ).ι
  let b := LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y
  have : IsIso b := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  have h := small_rightMappingSpace_printedPresheaves (g.app _ x) (g.app _ y)
  intro d
  let := h d
  exact small_of_injective ((((rightMappingSpaceIso x y) ≪≫ asIso b).app d).toEquiv.injective)

set_option backward.isDefEq.respectTransparency false in
omit [C.Quasicategory] in
private theorem small_rightMappingSpace_compactIndObjects (κ : Cardinal.{v})
    (x y : (compactIndObjects C κ : SSet.{u+1}) _⦋0⦌) :
    FunctorToTypes.Small.{u} (LeanFormalizations.Quasicategories.rightMappingSpace x y) := by
  let f := (compactIndObjects C κ).ι
  let a := LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y
  have : IsIso a := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  let e := rightMappingSpaceIso (f.app _ x) (f.app _ y)
  have h := small_rightMappingSpace_indObjects C κ (f.app _ x) (f.app _ y)
  intro d
  let := h d
  exact small_of_injective (((asIso a ≪≫ e.symm).app d).toEquiv.injective)

omit [C.Quasicategory] in
private theorem small_hom_compactIndObjects (κ : Cardinal.{v})
    (x y : (compactIndObjects C κ : SSet.{u+1}) _⦋0⦌) :
    Small.{u} (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  let := small_rightMappingSpace_compactIndObjects C κ x y (op ⦋0⦌)
  let e := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y
  apply small_of_surjective (f := fun t ↦ HomotopyCategory.homMk (e t))
  intro h
  obtain ⟨p, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom h
  exact ⟨e.symm p, congrArg HomotopyCategory.homMk (e.apply_symm_apply p)⟩

private def isoOfCommonRetractIdempotent {A : Type*} [Category A] {x y z : A}
    (r : Retract x z) (s : Retract y z) (he : r.r ≫ r.i = s.r ≫ s.i) : y ≅ x where
  hom := s.i ≫ r.r
  inv := r.i ≫ s.r
  hom_inv_id := calc
    _ = s.i ≫ (r.r ≫ r.i) ≫ s.r := by simp only [Category.assoc]
    _ = (s.i ≫ s.r) ≫ (s.i ≫ s.r) := by rw [he]; simp only [Category.assoc]
    _ = 𝟙 _ := by rw [s.retract, Category.id_comp]
  inv_hom_id := calc
    _ = r.i ≫ (s.r ≫ s.i) ≫ r.r := by simp only [Category.assoc]
    _ = (r.i ≫ r.r) ≫ (r.i ≫ r.r) := by rw [← he]; simp only [Category.assoc]
    _ = 𝟙 _ := by rw [r.retract, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- A small collection of splitting idempotents on representables supplies a
small, essentially surjective collection of vertices in the compact target. -/
theorem compactIndObjects_essentiallySmall {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsEssentiallySmallQuasicategory.{u} (compactIndObjects C κ : SSet.{u+1}) := by
  let D := (compactIndObjects C κ : SSet.{u+1})
  let R (a : C _⦋0⦌) := HomotopyCategory.mk (printedCompactIndYonedaVertex C hκ a)
  let E := Σ a : C _⦋0⦌, (R a ⟶ R a)
  let : ∀ a, Small.{u} (R a ⟶ R a) := fun a ↦ small_hom_compactIndObjects C κ _ _
  let : Small.{u} E := inferInstanceAs (Small.{u} (Σ a : C _⦋0⦌, (R a ⟶ R a)))
  let L := {p : E // ∃ x : D _⦋0⦌, ∃ r : Retract (HomotopyCategory.mk x) (R p.1), r.r ≫ r.i = p.2}
  let rep (l : L) : D _⦋0⦌ := l.property.choose
  let V : Set (D _⦋0⦌) := Set.range rep
  let P : ObjectProperty D.HomotopyCategory := fun x ↦ HomotopyCategory.objEquiv x ∈ V
  let B := fullSubcategory D P
  have hB : IsEssentiallySmallQuasicategory.{u} (B : SSet.{u+1}) := by
    apply (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall D).1 _ V (small_range rep)
    intro x y
    refine ⟨rightMappingSpace x y, ?_, rightMappingSpace_kanComplex _ _, 𝟙 _,
      simplicialGeometricWeakEquivalences.id_mem _⟩
    intro d
    let := small_rightMappingSpace_compactIndObjects C κ x y d
    exact small_of_injective (((rightMappingSpaceIso x y).app d).toEquiv.injective)
  have hEss : (mapHomotopyCategory B.ι).EssSurj := ⟨by
    intro z
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    obtain ⟨a, ⟨r⟩⟩ := exists_retract_printedCompactIndYonedaVertex C hκ y
    let l : L := ⟨⟨a, r.r ≫ r.i⟩, ⟨y, r, rfl⟩⟩
    obtain ⟨s, hs⟩ := l.property.choose_spec
    let b : (B : SSet.{u+1}) _⦋0⦌ := ⟨rep l,
      (mem_fullSubcategory_obj_zero P _).2 (by change rep l ∈ V; exact ⟨l, rfl⟩)⟩
    exact ⟨HomotopyCategory.mk b, ⟨isoOfCommonRetractIdempotent r s hs.symm⟩⟩⟩
  have hι : SimplicialMap.IsCategoricalEquivalence B.ι :=
    (SimplicialMap.isGeometricEquivalence_iff B.ι).2
    ⟨isFullyFaithful_fullSubcategory_ι P, hEss⟩
  obtain ⟨K, hK, hq, f, hf⟩ := hB
  exact ⟨K, hK, hq, f ≫ B.ι, categoricalEquivalences.comp_mem _ _ hf hι.categoricalEquivalences⟩

/-- **HTT Lemma 5.4.2.4.** The original Yoneda map into the full subcategory
of compact Ind-objects is an idempotent completion with a small target up
to categorical equivalence. -/
theorem printedCompactIndYoneda_isIdempotentCompletion_and_essentiallySmall
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsIdempotentCompletion (printedCompactIndYoneda C hκ) ∧
      IsEssentiallySmallQuasicategory.{u} (compactIndObjects C κ : SSet.{u+1}) :=
  ⟨printedCompactIndYoneda_isIdempotentCompletion C hκ, compactIndObjects_essentiallySmall C hκ⟩

end

end HigherToposTheory
