module

public import HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.RelativeColimits

/-!
# Reflection from colimit presentations

For a full subcategory of a quasicategory, a colimit presentation of an object
by a diagram in the subcategory gives a localization of that object whenever
the diagram also has a colimit in the subcategory. Both colimit cones are used
through the restriction maps of their actual undercategories.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem isHInitial_iff_of_trivialKanFibration
    {X Y : SSet.{u}} {f : X ⟶ Y} (hf : trivialKanFibrations f) (x : X _⦋0⦌) :
    SimplicialMap.IsHInitial x ↔ SimplicialMap.IsHInitial (f.app (op ⦋0⦌) x) :=
  (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (.of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms])) x).symm

private theorem trivialKanFibrations_baseChangeMap
    {X Y C Q : SSet.{u}} {f : X ⟶ Y} {p : X ⟶ C} {q : Y ⟶ C}
    (w : f ≫ q = p) (i : Q ⟶ C) (hf : trivialKanFibrations f) :
    trivialKanFibrations (baseChangeMap w i) := by
  have h : (monomorphisms SSet.{u}).rlp f := by rwa [SSet.rlp_monomorphisms]
  have h' := (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_baseChangeMap w i) h
  rwa [SSet.rlp_monomorphisms] at h'

private theorem localizationUndercategoryVertex_eq
    {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))
    (x : C _⦋0⦌) (hx : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x)
    (z : (localizationUndercategory C P x) _⦋0⦌)
    (h : (simplicialUndercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
      Δ[0] ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst _ _)).val =
        (simplicialJoinStdIso 0 0).hom ≫ f) :
    hx ▸ localizationUndercategoryVertex P f hd = z := by
  subst x
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  let i := (fullSubcategory C P).ι
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ f =
      (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.snd (simplicialUndercategoryProjection p) i ≫ i := by
    rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, ← h,
      ← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition]
  change localizationUndercategoryVertex P f hd = z
  apply SSet.yonedaEquiv.symm.injective
  rw [show SSet.yonedaEquiv.symm z = SSet.const z from SSet.yonedaEquiv_symm_zero z]
  unfold localizationUndercategoryVertex
  rw [Equiv.symm_apply_apply]
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    apply (simplicialUndercategoryHomEquiv p Δ[0]).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext h.symm
  · rw [pullback.lift_snd]
    apply (cancel_mono i).1
    rw [Category.assoc, ← h₁, SSet.const_comp, stdSimplex.δ_zero_eq_const]
    rw [SSet.const_comp]
    rfl

private theorem isHInitial_localizationUndercategory_transport
    {C : SSet.{u}} {P : ObjectProperty C.HomotopyCategory}
    {x y : C _⦋0⦌} (h : x = y) (z : (localizationUndercategory C P x) _⦋0⦌) :
    SimplicialMap.IsHInitial (h ▸ z : (localizationUndercategory C P y) _⦋0⦌) ↔
      SimplicialMap.IsHInitial z := by
  subst y
  rfl

private theorem exists_localizationMorphisms_of_initial
    {C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (x : C _⦋0⦌) (z : (localizationUndercategory C P x) _⦋0⦌)
    (hz : SimplicialMap.IsHInitial z) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ C,
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧ IsLocalizationMorphism P f := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let i := (fullSubcategory C P).ι
  let a := (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst (simplicialUndercategoryProjection p) i
  let b := (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.snd (simplicialUndercategoryProjection p) i
  let e := simplicialUndercategoryHomEquiv p (Δ[0] : SSet.{u}) a
  let f := (simplicialJoinStdIso 0 0).inv ≫ e.val
  have hJoin : (simplicialJoinStdIso 0 0).hom ≫ f = e.val := Iso.hom_inv_id_assoc _ _
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ f = p := by
    rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, hJoin]
    exact e.property
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ f = b ≫ i := by
    rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, hJoin,
      ← simplicialUndercategoryProjection_homEquiv]
    dsimp only [a, b]
    rw [Category.assoc, pullback.condition, Category.assoc]
  have hx : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h₀
    exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv h₀).trans
      (SSet.yonedaEquiv_const _))
  let t := SSet.yonedaEquiv b
  have ht : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = t.val := by
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h₁
    change _ = i.app (op ⦋0⦌) t
    rw [← SSet.yonedaEquiv_comp, ← h₁, SSet.yonedaEquiv_const]
  have hd : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
    ht ▸ (mem_fullSubcategory_obj_zero P t.val).1 t.property
  refine ⟨f, hx, (isLocalizationMorphism_iff_isHInitial P f hd).2 ?_⟩
  have he := localizationUndercategoryVertex_eq P f hd x hx z hJoin.symm
  apply (isHInitial_localizationUndercategory_transport hx _).1
  exact he.symm ▸ hz

set_option backward.isDefEq.respectTransparency false in
/-- Given a colimit cone in the ambient category and a colimit in the full
subcategory on the same base diagram, the ambient apex has a localization.
The two restriction maps are the base changes of the ambient undercategory
restrictions to the base and to the cone point. -/
theorem exists_localizationMorphism_of_colimit_presentation
    {C K : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (d : K ⟶ (fullSubcategory C P : SSet.{u}))
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
    (hbase : simplicialRightConeDiagram.app K ≫ c = d ≫ (fullSubcategory C P).ι)
    (q : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{u})) (hq : IsColimitDiagram q)
    (hd : simplicialRightConeDiagram.app K ≫ q = d)
    (x : C _⦋0⦌) (hx : simplicialRightConePoint.app K ≫ c = SSet.const x) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ C,
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧ IsLocalizationMorphism P f := by
  let Q := fullSubcategory C P
  let : (Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  let p := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let i := simplicialRightConeDiagram.app K
  let j := simplicialRightConePoint.app K
  let r := simplicialUndercategoryChange (r := d ≫ Q.ι) c i (𝟙 C)
    (by rw [Category.comp_id]; exact hbase)
  let s := simplicialUndercategoryChange (r := p) c j (𝟙 C)
    (by rw [Category.comp_id]; exact hx)
  have hrAux (b : K ⟶ C) (h : i ≫ c = b) :
      trivialKanFibrations
        (simplicialUndercategoryChange (r := b) c i (𝟙 C) (by rwa [Category.comp_id])) := by
    subst b
    exact (isColimitDiagram_iff_trivialKanFibrations_restrict c).1 hc
  have hr : trivialKanFibrations r := hrAux _ hbase
  have hsAux (a : (Δ[0] : SSet.{u}) ⟶ C) (h : j ≫ c = a) :
      trivialKanFibrations
        (simplicialUndercategoryChange (r := a) c j (𝟙 C) (by rwa [Category.comp_id])) := by
    subst a
    exact trivialKanFibrations_simplicialUndercategoryRestrict j
      (isRightAnodyne_simplicialRightConePoint K) c
  have hs : trivialKanFibrations s := hsAux _ hx
  have wr : r ≫ simplicialUndercategoryProjection (d ≫ Q.ι) =
      simplicialUndercategoryProjection c := by
    rw [simplicialUndercategoryChange_projection, Category.comp_id]
  have ws : s ≫ simplicialUndercategoryProjection p = simplicialUndercategoryProjection c := by
    rw [simplicialUndercategoryChange_projection, Category.comp_id]
  let R := baseChangeMap wr Q.ι
  let T := baseChangeMap ws Q.ι
  have hR : trivialKanFibrations R := trivialKanFibrations_baseChangeMap wr Q.ι hr
  have hT : trivialKanFibrations T := trivialKanFibrations_baseChangeMap ws Q.ι hs
  let e := (isPullback_simplicialUndercategory_fullSubcategory P d).isoPullback
  have he : trivialKanFibrations e.hom := trivialKanFibrations.of_isIso _
  let v := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hd⟩
  have hv : SimplicialMap.IsHInitial v := by
    apply (isInfinityColimit_iff_isHInitial d v).1
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hq
  obtain ⟨t, ht⟩ := exists_section_of_trivialKanFibrations hR
  let z := t.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) v)
  have hz : SimplicialMap.IsHInitial z := by
    apply (isHInitial_iff_of_trivialKanFibration hR z).2
    have h : R.app (op ⦋0⦌) z = e.hom.app (op ⦋0⦌) v :=
      ConcreteCategory.congr_hom (congr_app ht (op ⦋0⦌)) _
    rw [h]
    exact (isHInitial_iff_of_trivialKanFibration he v).1 hv
  exact exists_localizationMorphisms_of_initial P x _ ((isHInitial_iff_of_trivialKanFibration hT z).1 hz)

end

end HigherToposTheory
