module

public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter5.LocalizationColimits
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import all HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Localization of the cone point of a colimit cone

Let `P` be a property of the objects of a quasicategory `C`, and let `q` be a colimit cone in `C`
such that the objects of the diagram have the property `P`. If the cone point `x` has a
`P`-localization `x ⟶ t`, then the diagram has a colimit in the full subcategory of the objects with
the property `P`, and its cone point is equivalent to `t`
(`exists_isColimitDiagram_fullSubcategory_of_isLocalizationMorphism`).

If the full subcategory is reflective, this is the usual construction of its colimits. Here only the
cone point needs a localization. The proof reduces to the reflective case: in the full subcategory
of `C` given by `x` and the objects with the property `P`, all objects have a `P`-localization.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.LocalizationLeftAdjoints
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory]

omit [C.Quasicategory] in
/-- Precomposition with an edge of a full subcategory is an equivalence on the mapping spaces of
the subcategory if and only if it is one on the mapping spaces of `C`. -/
private theorem isIso_precompose_iff_map {D : SSet.{u}} [D.Quasicategory] {i : D ⟶ C}
    (hi : SimplicialMap.IsFullyFaithful i) {a b : D _⦋0⦌} (e : Edge a b) (z : D _⦋0⦌) :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
        (SimplicialMap.homotopyEnrichmentVertex D z)) ↔
      IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge (e.map i))
        (SimplicialMap.homotopyEnrichmentVertex C (i.app (op ⦋0⦌) z))) := by
  have h₁ := isIso_hMap_of_fullyFaithful i hi a z
  have h₂ := isIso_hMap_of_fullyFaithful i hi b z
  exact (@isIso_comp_right_iff _ _ _ _ _ _ _ h₁).symm.trans
    ((iff_of_eq (congrArg (fun f ↦ IsIso f) (preHom_map i e z))).trans
      (@isIso_comp_left_iff _ _ _ _ _ _ _ h₂))

omit [C.Quasicategory] in
/-- A full subcategory of `C` is a full subcategory of each larger full subcategory. -/
private theorem exists_isIso_fullSubcategory_of_le {P W : ObjectProperty C.HomotopyCategory}
    (h : ∀ x, P x → W x) :
    ∃ ψ : (fullSubcategory (fullSubcategory C W : SSet.{u})
        (P.inverseImage (mapHomotopyCategory (fullSubcategory C W).ι)) : SSet.{u}) ⟶
          (fullSubcategory C P : SSet.{u}),
      IsIso ψ ∧ ψ ≫ (fullSubcategory C P).ι =
        (fullSubcategory (fullSubcategory C W : SSet.{u}) _).ι ≫ (fullSubcategory C W).ι := by
  let A := fullSubcategory C W
  let P' : ObjectProperty (A : SSet.{u}).HomotopyCategory :=
    P.inverseImage (mapHomotopyCategory A.ι)
  have hle : fullSubcategory C P ≤ A := fun d x hx v ↦ h _ (hx v)
  let φ : (fullSubcategory C P : SSet.{u}) ⟶ (fullSubcategory (A : SSet.{u}) P' : SSet.{u}) :=
    Subcomplex.lift (Subcomplex.homOfLE hle) (range_le_fullSubcategory_of_vertices P' _ fun x ↦
      (mem_fullSubcategory_obj_zero P x.val).1 x.property)
  have hφ : φ ≫ (fullSubcategory (A : SSet.{u}) P').ι = Subcomplex.homOfLE hle :=
    Subcomplex.lift_ι _ _
  let ψ : (fullSubcategory (A : SSet.{u}) P' : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}) :=
    Subcomplex.lift ((fullSubcategory (A : SSet.{u}) P').ι ≫ A.ι)
      (range_le_fullSubcategory_of_vertices P _ fun x ↦
        (mem_fullSubcategory_obj_zero P' x.val).1 x.property)
  have hψ : ψ ≫ (fullSubcategory C P).ι = (fullSubcategory (A : SSet.{u}) P').ι ≫ A.ι :=
    Subcomplex.lift_ι _ _
  refine ⟨ψ, ⟨φ, ?_, ?_⟩, hψ⟩
  · apply (cancel_mono (fullSubcategory (A : SSet.{u}) P').ι).1
    apply (cancel_mono A.ι).1
    simp only [Category.assoc, hφ, Subcomplex.homOfLE_ι, Category.id_comp]
    exact hψ
  · apply (cancel_mono (fullSubcategory C P).ι).1
    rw [Category.assoc, hψ, ← Category.assoc, hφ, Subcomplex.homOfLE_ι, Category.id_comp]

variable {K : SSet.{u}}

/-- **Localizing the cone point.** Let `q` be a colimit cone in a quasicategory `C` whose diagram
consists of objects with a property `P`, and let `e` be a `P`-localization of its cone point with
target `t`. Then the same diagram has a colimit cone in the full subcategory of the objects with the
property `P`, with a cone point equivalent to `t`. -/
theorem exists_isColimitDiagram_fullSubcategory_of_isLocalizationMorphism
    {P : ObjectProperty C.HomotopyCategory} {q : simplicialRightCone K ⟶ C}
    (hq : IsColimitDiagram q)
    (hK : ∀ k : K _⦋0⦌, P (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)))
    {t : C _⦋0⦌} (e : Edge (colimitConeApex q) t)
    (he : IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge)) :
    ∃ r : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ r ≫ (fullSubcategory C P).ι =
          simplicialRightConeDiagram.app K ≫ q ∧
        IsColimitDiagram r ∧
        Nonempty (HomotopyCategory.mk (colimitConeApex (r ≫ (fullSubcategory C P).ι)) ≅
          HomotopyCategory.mk t) := by
  let x := colimitConeApex q
  let W : ObjectProperty C.HomotopyCategory := fun y ↦ P y ∨ y = HomotopyCategory.mk x
  let A := fullSubcategory C W
  let i := A.ι
  let : (A : SSet.{u}).Quasicategory := fullSubcategory_quasicategory W
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι W
  let P' : ObjectProperty (A : SSet.{u}).HomotopyCategory := P.inverseImage (mapHomotopyCategory i)
  let : (fullSubcategory (A : SSet.{u}) P' : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory P'
  have he' := (isLocalizationMorphism_iff_isIso_precompose_edge P e).1 he
  -- The localization `e` as an edge of `A`.
  have ht : t ∈ A.obj (op ⦋0⦌) := (mem_fullSubcategory_obj_zero W _).2 (.inl he'.1)
  have hmem (hx : x ∈ A.obj (op ⦋0⦌)) : e.edge ∈ A.obj (op ⦋1⦌) := fun v ↦ by
    obtain rfl | rfl : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
      obtain ⟨a, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
      fin_cases a
      exacts [.inl SimplexCategory.δ_one_eq_const.symm, .inr SimplexCategory.δ_zero_eq_const.symm]
    · exact (mem_fullSubcategory_obj_zero W _).1 (e.src_eq.symm ▸ hx)
    · exact (mem_fullSubcategory_obj_zero W _).1 (e.tgt_eq.symm ▸ ht)
  let ê (hx : x ∈ A.obj (op ⦋0⦌)) : Edge (X := (A : SSet.{u})) ⟨x, hx⟩ ⟨t, ht⟩ :=
    Edge.mk ⟨e.edge, hmem hx⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  have hê (hx) : IsLocalizationMorphism P' (SSet.yonedaEquiv.symm (ê hx).edge) :=
    (isLocalizationMorphism_iff_isIso_precompose_edge P' (ê hx)).2 ⟨he'.1, fun z hz ↦
      (isIso_precompose_iff_map hi (ê hx) z).2 (he'.2 z.val hz)⟩
  -- All objects of `A` have a localization.
  have hloc (c : (A : SSet.{u}) _⦋0⦌) : ∃ f : (Δ[1] : SSet.{u}) ⟶ (A : SSet.{u}),
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = c ∧ IsLocalizationMorphism P' f := by
    rcases c with ⟨c, hcA⟩
    by_cases hc : P (HomotopyCategory.mk c)
    · refine ⟨SSet.yonedaEquiv.symm (Edge.id (X := (A : SSet.{u})) ⟨c, hcA⟩).edge, edgeMap_source _,
        (isLocalizationMorphism_iff_isIso_precompose_edge P' _).2 ⟨hc, fun z _ ↦ ?_⟩⟩
      have := (isIso_eEdge_iff (Edge.id (X := (A : SSet.{u})) ⟨c, hcA⟩)).2 (by
        rw [HomotopyCategory.homMk_id]
        infer_instance)
      exact isIso_preHom (eEdge (Edge.id (X := (A : SSet.{u})) ⟨c, hcA⟩)) _
    · obtain rfl : c = colimitConeApex q := congrArg HomotopyCategory.objEquiv
        (((mem_fullSubcategory_obj_zero W _).1 hcA).resolve_left hc)
      exact ⟨_, edgeMap_source _, hê hcA⟩
  obtain ⟨L, hL⟩ := isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism P' hloc
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  -- The colimit cone lies in `A`.
  let q' : simplicialRightCone K ⟶ (A : SSet.{u}) := Subcomplex.lift q (by
    apply simplicialJoin_range_le_fullSubcategory
    · exact range_le_fullSubcategory_of_vertices _ _ fun k ↦ .inl (hK k)
    · apply range_le_fullSubcategory_of_vertices
      intro y
      obtain rfl : y = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact .inr (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_comp _ _).symm))
  have hq' : q' ≫ i = q := Subcomplex.lift_ι _ _
  have hcolim : IsColimitDiagram q' := isColimitDiagram_of_fullSubcategory W q' (hq'.symm ▸ hq)
  let j := (fullSubcategory (A : SSet.{u}) P').ι
  let p : K ⟶ (fullSubcategory (A : SSet.{u}) P' : SSet.{u}) :=
    Subcomplex.lift (simplicialRightConeDiagram.app K ≫ q')
      (range_le_fullSubcategory_of_vertices _ _ fun k ↦ hK k)
  have hp : p ≫ j = simplicialRightConeDiagram.app K ≫ q' := Subcomplex.lift_ι _ _
  obtain ⟨-, -, -, E, hE, hE₀, -, hE₁, hcolim'⟩ := hL.localizationColimit
    (isFullyFaithful_fullSubcategory_ι P') p q' hp.symm hcolim
  let r := SSet.ι₁ ≫ E
  -- Its cone point is equivalent to `L(x)`, `L(t)` and `t`.
  let v := simplicialRightConeVertex K
  have apex {D : SSet.{u}} (c : simplicialRightCone K ⟶ D) : colimitConeApex c = c.app (op ⦋0⦌) v :=
    SSet.yonedaEquiv_comp _ _
  have hx : x ∈ A.obj (op ⦋0⦌) := (mem_fullSubcategory_obj_zero W _).2 (.inr rfl)
  have hv : q'.app (op ⦋0⦌) v = ⟨x, hx⟩ := Subtype.ext (apex q).symm
  let t' : (fullSubcategory (A : SSet.{u}) P' : SSet.{u}) _⦋0⦌ :=
    ⟨⟨t, ht⟩, (mem_fullSubcategory_obj_zero P' _).2 he'.1⟩
  have e₁ : HomotopyCategory.mk (L.app (op ⦋0⦌) ⟨x, hx⟩) ≅
      HomotopyCategory.mk (r.app (op ⦋0⦌) v) := by
    have := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff E).1 hE v
    have h₀ : L.app (op ⦋0⦌) ⟨x, hx⟩ = (SSet.ι₀ ≫ E).app (op ⦋0⦌) v := by
      rw [hE₀, ← hv]
      rfl
    exact eqToIso (congrArg _ (h₀.trans (cylinderEdge_src E v).symm)) ≪≫
      asIso (homMk (Edge.mk' (cylinderEdge E v))) ≪≫
        eqToIso (congrArg _ (cylinderEdge_tgt E v))
  have e₂ : HomotopyCategory.mk (L.app (op ⦋0⦌) ⟨x, hx⟩) ≅
      HomotopyCategory.mk (L.app (op ⦋0⦌) ⟨t, ht⟩) := by
    have : IsIso (homMk ((ê hx).map L)) :=
      (isIso_map_edge_iff_preHom_rightAdjoint hL (ê hx)).2 fun y ↦
        ((isLocalizationMorphism_iff_isIso_precompose_edge P' (ê hx)).1 (hê hx)).2 _
          ((mem_fullSubcategory_obj_zero P' _).1 y.property)
    exact asIso (homMk ((ê hx).map L))
  obtain ⟨e₃⟩ : Nonempty (HomotopyCategory.mk (L.app (op ⦋0⦌) ⟨t, ht⟩) ≅
      HomotopyCategory.mk t') := by
    obtain ⟨hj⟩ := (isFullyFaithful_fullSubcategory_ι P').ordinary
    have h₁ : (mapHomotopyCategory (fullSubcategory (A : SSet.{u}) P').ι).Full := hj.full
    have h₂ : (mapHomotopyCategory (fullSubcategory (A : SSet.{u}) P').ι).Faithful := hj.faithful
    have h₃ : IsIso adj.counit := adj.counit_isIso_of_R_fully_faithful
    exact ⟨(@asIso _ _ _ _ _ h₃).app (HomotopyCategory.mk t')⟩
  obtain ⟨ψ, _, hψ⟩ := exists_isIso_fullSubcategory_of_le (P := P) (W := W) fun _ h ↦ .inl h
  refine ⟨r ≫ ψ, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso ψ) r).2 hcolim', ⟨?_⟩⟩
  · refine (congrArg (simplicialRightConeDiagram.app K ≫ ·) ((Category.assoc r ψ _).trans
      ((congrArg (r ≫ ·) hψ).trans (Category.assoc r j i).symm))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ j) hE₁).trans hp))).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (simplicialRightConeDiagram.app K ≫ ·) hq')
  · have h := ConcreteCategory.congr_hom (congr_app hψ (op ⦋0⦌)) (r.app (op ⦋0⦌) v)
    exact eqToIso (congrArg HomotopyCategory.mk ((apex _).trans h)) ≪≫
      (mapHomotopyCategory (j ≫ i)).mapIso (e₁.symm ≪≫ e₂ ≪≫ e₃)

end

end HigherToposTheory
