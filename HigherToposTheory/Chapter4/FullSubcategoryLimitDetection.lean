module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.OneSidedFibrationDuality

/-!
# Detecting limit diagrams on full subcategories

HTT Remark 1.2.13.7 says that a full subcategory reflects limits and
colimits. This file proves a converse used for size reduction. A cone in a
simplicial set `C` is a limit diagram as soon as it is a limit diagram in
every full simplicial subset of `C` spanned by the vertices of the cone and
finitely many further vertices.

The reason is that each boundary extension problem in the overcategory only
involves the vertices of the cone and the finitely many vertices of a
boundary `∂Δ[n + 1]`. Over such a full subcategory, the actual overcategory is
the relative link of the ambient overcategory
(`fullSubcategoryLinkIso`), so a solution there is a solution in `C`.

This is the size reduction used for HTT Corollary 4.2.4.8: the coherent
nerve of the bifibrant objects of a model category whose objects form a
large type is tested on full subcategories with a small set of objects.

* `isLimitDiagram_of_forall_finite_fullSubcategory`
* `isColimitDiagram_of_forall_finite_fullSubcategory`
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

open PointwiseKanExtension

noncomputable section

/-- The object property of the homotopy category given by a set of vertices. -/
abbrev vertexObjectProperty {C : SSet.{u}} (T : Set (C _⦋0⦌)) :
    ObjectProperty C.HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ T

/-- Postcomposition of the vertex attached to an actual cone. -/
private theorem postcomp_vertexEquiv_val {K C D : SSet.{u}} (p : K ⟶ C) (i : C ⟶ D)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    (simplicialOvercategoryVertexEquiv (p ≫ i)
      ((simplicialOvercategoryPostcomp p i).app (op ⦋0⦌) c)).val =
      (simplicialOvercategoryVertexEquiv p c).val ≫ i := by
  have hy : SSet.yonedaEquiv.symm ((simplicialOvercategoryPostcomp p i).app (op ⦋0⦌) c) =
      SSet.yonedaEquiv.symm c ≫ simplicialOvercategoryPostcomp p i := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [simplicialOvercategoryVertexEquiv_apply_val, hy, simplicialOvercategoryHomEquiv_postcomp,
    ← simplicialOvercategoryVertexEquiv_apply_val]

set_option backward.isDefEq.respectTransparency false in
/-- A boundary extension problem in the ambient overcategory whose vertices
lie in a full subcategory is solved by the limit property in that full
subcategory. -/
private theorem extend_of_fullSubcategory {K C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory)
    (p : K ⟶ (fullSubcategory C P : SSet.{u}))
    (c : (simplicialOvercategory p) _⦋0⦌) (hc : IsInfinityLimit p c) {n : ℕ}
    (f : (∂Δ[n + 1] : SSet.{u}) ⟶ simplicialOvercategory (p ≫ (fullSubcategory C P).ι))
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex n) =
      (simplicialOvercategoryPostcomp p (fullSubcategory C P).ι).app (op ⦋0⦌) c)
    (hr : ∀ t : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌, P (SSet.HomotopyCategory.mk
      ((f ≫ simplicialOvercategoryProjection _).app (op ⦋0⦌) t))) :
    ∃ g : Δ[n + 1] ⟶ simplicialOvercategory (p ≫ (fullSubcategory C P).ι),
      (∂Δ[n + 1]).ι ≫ g = f := by
  let i := (fullSubcategory C P).ι
  let e := fullSubcategoryLinkIso P p
  let proj := simplicialOvercategoryProjection (p ≫ i)
  have hr' : SSet.Subcomplex.range (f ≫ proj) ≤ fullSubcategory C P :=
    range_le_fullSubcategory_of_vertices P _ hr
  let f' := SSet.Subcomplex.lift (f ≫ proj) hr'
  have hf' : f' ≫ i = f ≫ proj := SSet.Subcomplex.lift_ι _ _
  let ft : (∂Δ[n + 1] : SSet.{u}) ⟶ relativeLink i (p ≫ i) := pullback.lift f f' hf'.symm
  have hmono : Mono (simplicialOvercategoryPostcomp p i) := by
    rw [← fullSubcategoryLinkIso_hom_fst]
    infer_instance
  have hcomp : (ft ≫ e.inv) ≫ simplicialOvercategoryPostcomp p i = f := by
    rw [← fullSubcategoryLinkIso_hom_fst, Category.assoc, e.inv_hom_id_assoc, pullback.lift_fst]
  have hlast : (ft ≫ e.inv).app (op ⦋0⦌) (boundaryLastVertex n) = c := by
    have hinj := (NatTrans.mono_iff_mono_app (simplicialOvercategoryPostcomp p i)).1 hmono
      (op ⦋0⦌)
    rw [mono_iff_injective] at hinj
    apply hinj
    change ((ft ≫ e.inv) ≫ simplicialOvercategoryPostcomp p i).app (op ⦋0⦌)
      (boundaryLastVertex n) = _
    rw [hcomp]
    exact hf
  obtain ⟨g, hg⟩ := hc n (ft ≫ e.inv) hlast
  refine ⟨g ≫ simplicialOvercategoryPostcomp p i, ?_⟩
  rw [← Category.assoc, hg, hcomp]

set_option backward.isDefEq.respectTransparency false in
/-- A cone `q : Δ⁰ ⋆ K ⟶ C` is a limit diagram when, for every finite set `S`
of vertices, its corestriction to the full subcategory spanned by the vertices
of `q` and `S` is a limit diagram. -/
theorem isLimitDiagram_of_forall_finite_fullSubcategory {K C : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (h : ∀ S : Set (C _⦋0⦌), S.Finite →
      ∀ q' : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (fullSubcategory C
          (vertexObjectProperty (Set.range (q.app (op ⦋0⦌)) ∪ S)) : SSet.{u}),
        q' ≫ (fullSubcategory C _).ι = q → IsLimitDiagram q') :
    IsLimitDiagram q := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  change IsFinal (simplicialOvercategory p) ((simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩)
  intro n f hf
  let S : Set (C _⦋0⦌) := Set.range ((f ≫ simplicialOvercategoryProjection p).app (op ⦋0⦌))
  have hS : S.Finite := Set.finite_range _
  let P : ObjectProperty C.HomotopyCategory :=
    vertexObjectProperty (Set.range (q.app (op ⦋0⦌)) ∪ S)
  let i := (fullSubcategory C P).ι
  have hq : SSet.Subcomplex.range q ≤ fullSubcategory C P :=
    range_le_fullSubcategory_of_vertices P q (fun x ↦ Or.inl ⟨x, rfl⟩)
  let q' := SSet.Subcomplex.lift q hq
  have hq' : q' ≫ i = q := SSet.Subcomplex.lift_ι _ _
  have hlim : IsLimitDiagram q' := h S hS q' hq'
  have key : ∀ (p₁ : K ⟶ C) (e : (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q') ≫ i = p₁)
      (f₁ : (∂Δ[n + 1] : SSet.{u}) ⟶ simplicialOvercategory p₁)
      (_ : (simplicialOvercategoryVertexEquiv p₁
        (f₁.app (op ⦋0⦌) (boundaryLastVertex n))).val = q' ≫ i)
      (_ : ∀ t : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌, P (SSet.HomotopyCategory.mk
        ((f₁ ≫ simplicialOvercategoryProjection p₁).app (op ⦋0⦌) t))),
      ∃ g : Δ[n + 1] ⟶ simplicialOvercategory p₁, (∂Δ[n + 1]).ι ≫ g = f₁ := by
    intro p₁ e f₁ hf₁ hr₁
    subst e
    refine extend_of_fullSubcategory P _ _ hlim f₁ ?_ hr₁
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [hf₁, postcomp_vertexEquiv_val, Equiv.apply_symm_apply]
  refine key p (by rw [Category.assoc, hq']) f ?_ (fun t ↦ Or.inr ⟨t, rfl⟩)
  rw [hf, Equiv.apply_symm_apply]
  exact hq'.symm

private theorem joinMap_id_aux (A B : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 B) = 𝟙 (simplicialJoin A B) :=
  simplicialJoinBifunctor.map_id (A, B)

private theorem isInfinityLimit_eq_diagram_aux {K C : SSet.{u}} {p q : K ⟶ C} (h : p = q)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hp : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f = p)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f = q) :
    IsInfinityLimit p ((simplicialOvercategoryVertexEquiv p).symm ⟨f, hp⟩) ↔
      IsInfinityLimit q ((simplicialOvercategoryVertexEquiv q).symm ⟨f, hq⟩) := by
  subst h; rfl

/-- Postcomposing a limit diagram with an isomorphism `C ≅ D` preserves `IsLimitDiagram`. -/
private theorem isLimitDiagram_iff_postcomp_iso_aux {K C D : SSet.{u}}
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (e : C ≅ D) :
    IsLimitDiagram f ↔ IsLimitDiagram (f ≫ e.hom) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f
  let eOver : simplicialOvercategory p ≅ simplicialOvercategory (p ≫ e.hom) :=
    { hom := simplicialOvercategoryChange (r := p ≫ e.hom) p (𝟙 K) e.hom (by simp)
      inv := simplicialOvercategoryChange (r := p) (p ≫ e.hom) (𝟙 K) e.inv (by simp)
      hom_inv_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialOvercategoryHomEquiv p T.unop).injective; apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_change,
          joinMap_id_aux, Category.id_comp, Category.id_comp, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      inv_hom_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialOvercategoryHomEquiv (p ≫ e.hom) T.unop).injective; apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_change,
          joinMap_id_aux, Category.id_comp, Category.id_comp, Category.assoc, Iso.inv_hom_id,
          Category.comp_id] }
  have hc : eOver.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
      (simplicialOvercategoryVertexEquiv (p ≫ e.hom)).symm ⟨f ≫ e.hom, by simp [p]⟩ := by
    apply (simplicialOvercategoryVertexEquiv (p ≫ e.hom)).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply]
    have hcomp : SSet.yonedaEquiv.symm
        (eOver.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩)) =
        SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) ≫ eOver.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hcomp, simplicialOvercategoryHomEquiv_change, joinMap_id_aux, Category.id_comp]
    have hf : SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
        (simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨f, rfl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialOvercategoryVertexEquiv_symm_apply p ⟨f, rfl⟩
    rw [hf, Equiv.apply_symm_apply]
  have heq : p ≫ e.hom = simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f ≫ e.hom := by
    simp [p, Category.assoc]
  rw [IsLimitDiagram, IsLimitDiagram, IsInfinityLimit, IsInfinityLimit]
  have hiso : IsFinal (simplicialOvercategory p) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) ↔
      IsFinal (simplicialOvercategory (p ≫ e.hom))
        (eOver.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩)) := by
    refine ⟨fun h ↦ IsFinal.map_iso h eOver, fun h ↦ ?_⟩
    have h' := IsFinal.map_iso h eOver.symm
    rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at h'
  rw [hiso, hc]
  exact isInfinityLimit_eq_diagram_aux heq (f ≫ e.hom) (by simp [p]) rfl

/-- Precomposing with an isomorphism does not change the vertices hit. -/
private theorem range_app_inv_comp {X Y Z : SSet.{u}} (e : Y ≅ X) (g : Y ⟶ Z)
    (d : SimplexCategoryᵒᵖ) : Set.range ((e.inv ≫ g).app d) = Set.range (g.app d) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e.inv.app d x, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨e.hom.app d y, ?_⟩
    change g.app d (e.inv.app d (e.hom.app d y)) = _
    rw [Iso.hom_inv_id_app_apply]

set_option backward.isDefEq.respectTransparency false in
/-- A cocone `q : K ⋆ Δ⁰ ⟶ C` is a colimit diagram when,
for every finite set `S` of vertices, its corestriction to the full
subcategory spanned by the vertices of `q` and `S` is a colimit diagram. -/
theorem isColimitDiagram_of_forall_finite_fullSubcategory {K C : SSet.{u}}
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (h : ∀ S : Set (C _⦋0⦌), S.Finite →
      ∀ q' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C
          (vertexObjectProperty (Set.range (q.app (op ⦋0⦌)) ∪ S)) : SSet.{u}),
        q' ≫ (fullSubcategory C _).ι = q → IsColimitDiagram q') :
    IsColimitDiagram q := by
  rw [isColimitDiagram_iff_isLimitDiagram_op]
  apply isLimitDiagram_of_forall_finite_fullSubcategory
  intro S hS
  let S' : Set (C _⦋0⦌) := SSet.opObjEquiv '' S
  have hS' : S'.Finite := hS.image _
  let T : Set (C _⦋0⦌) := Set.range (q.app (op ⦋0⦌)) ∪ S'
  have hrange : Set.range (((opUnderJoin0Iso K).inv ≫ opFunctor.map q).app (op ⦋0⦌)) =
      SSet.opObjEquiv ⁻¹' Set.range (q.app (op ⦋0⦌)) := by
    rw [range_app_inv_comp]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨SSet.opObjEquiv x, rfl⟩
    · rintro ⟨x, hx⟩
      refine ⟨SSet.opObjEquiv.symm x, ?_⟩
      rw [SSet.opFunctor_map, Equiv.apply_symm_apply, hx, Equiv.symm_apply_apply]
  have hP : oppositeObjectProperty (vertexObjectProperty T) =
      vertexObjectProperty
        (Set.range (((opUnderJoin0Iso K).inv ≫ opFunctor.map q).app (op ⦋0⦌)) ∪ S) := by
    funext x
    apply propext
    cases x with | mk y => ?_
    obtain ⟨z, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    rw [oppositeObjectProperty_mk]
    simp only [vertexObjectProperty, ← SSet.HomotopyCategory.objEquiv_symm_apply,
      Equiv.apply_symm_apply, hrange, T, S', Set.mem_union, Set.mem_preimage,
      Set.mem_image_equiv]
  rw [← hP]
  intro q'' hq''
  have hq : SSet.Subcomplex.range q ≤ fullSubcategory C (vertexObjectProperty T) :=
    range_le_fullSubcategory_of_vertices _ q (fun x ↦ Or.inl ⟨x, rfl⟩)
  let q' := SSet.Subcomplex.lift q hq
  have hq' : q' ≫ (fullSubcategory C (vertexObjectProperty T)).ι = q :=
    SSet.Subcomplex.lift_ι _ _
  have hc := (isColimitDiagram_iff_isLimitDiagram_op q').1 (h S' hS' q' hq')
  let e := fullSubcategoryOppositeIso (vertexObjectProperty T)
  have heq : q'' = ((opUnderJoin0Iso K).inv ≫ opFunctor.map q') ≫ e.hom := by
    apply (cancel_mono (fullSubcategory C.op
      (oppositeObjectProperty (vertexObjectProperty T))).ι).1
    rw [hq'', Category.assoc, Category.assoc, fullSubcategoryOppositeIso_hom_ι,
      ← Functor.map_comp, hq']
  rw [heq]
  exact (isLimitDiagram_iff_postcomp_iso_aux _ e).1 hc

end

end HigherToposTheory
