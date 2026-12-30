module

public import HigherToposTheory.Chapter6.ColimitCompletion.Relations
public import HigherToposTheory.Chapter6.ColimitCompletion.Closure
public import HigherToposTheory.Chapter6.ColimitCompletion.SmallModel
public import HigherToposTheory.Chapter5.AccessibleLocalizationGenerators
public import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
public import HigherToposTheory.Chapter6.ColimitCompletion.PresheafSmallness
public import HigherToposTheory.Chapter5.PresheafCompactObjects
public import HigherToposTheory.Chapter5.PresheafPresentability
public import HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure

import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

/-!
# Compactness and smallness in the proof of HTT Lemma 6.3.4.2

Let `X = S⁻¹ P(C)` be the localization of `ColimitCompletion.Relations` and `L` its reflection.
Following the printed proof:

* the domain and codomain of each relation `s_a` are `κ`-compact objects of `P(C)`, so `X` is
  stable under `κ`-filtered colimits in `P(C)` and `L` carries `κ`-compact objects to `κ`-compact
  objects (HTT Proposition 5.5.1.4, which yields this step of Corollary 5.5.7.3);
* `D₀ ⊆ X`, the smallest collection of objects containing each `L(j(c))` and stable under
  `κ`-small colimits, consists of `κ`-compact objects;
* `D₀` has a model in `SSet.{u}`. Every `κ`-compact object of `X` is a retract of some `L(P)` with
  `P` in a small family of `κ`-compact presheaves: `P(C)` is `κ`-accessible (HTT Example 5.4.2.7),
  so every presheaf is a small `κ`-filtered colimit of objects of such a family.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall isKappaSmall_ulift_iff)
open HigherToposTheory.LocalEquivalences (IsLocal)
open scoped Simplicial

universe u

namespace HigherToposTheory.ColimitCompletion

noncomputable section

/-! ### `κ`-compact presheaves -/

section Presheaves

variable {C : SSet.{u}} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
include hκ

theorem hasSmallKappaFilteredColimits_presheaves :
    HasSmallKappaFilteredColimits.{u + 1, u, u} (presheaves C) κ :=
  hasSmallKappaFilteredColimits_printedPresheaves_of_regular C hκ

/-- Representable presheaves are `κ`-compact. -/
theorem isKappaCompactObject_yonedaVertex (c : C _⦋0⦌) :
    IsKappaCompactObject.{u + 1, u, u} κ ((printedYonedaEmbedding C).app (op ⦋0⦌) (ULift.up c)) :=
  isKappaCompactObject_printedYonedaVertex hκ c

theorem isKappaCompactObject_comp_yoneda {T : SSet.{u + 1}}
    (g : T ⟶ IndAmbient.lift.{u, u + 1}.obj C) (t : T _⦋0⦌) :
    IsKappaCompactObject.{u + 1, u, u} κ ((g ≫ printedYonedaEmbedding C).app (op ⦋0⦌) t) :=
  isKappaCompactObject_yonedaVertex hκ (g.app (op ⦋0⦌) t).down

end Presheaves

/-! ### The localization -/

section Localization

variable {C : SSet.{u}} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
  {ι : Type u} {shape : ι → SSet.{u}} (cone : ∀ a, simplicialRightCone (shape a) ⟶ C)
  (hshape : ∀ a, HasCardinalLT (shape a).N κ)

/-- An object of the localization is the reflection of its underlying presheaf. -/
theorem nonempty_iso_localization_ι (Y : (localPresheaves cone : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (((localPresheaves cone).ι ≫ localization cone).app (op ⦋0⦌) Y) ≅
      HomotopyCategory.mk Y) := by
  let G := (localPresheaves cone).ι
  let L := localization cone
  have hG : SimplicialMap.IsFullyFaithful G := isFullyFaithful_fullSubcategory_ι _
  obtain ⟨η, hη⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 (localization_isLeftAdjoint cone)
  have h := (isLocal_invertedArrows_iff_isIso_unit (localization_isLeftAdjoint cone) hG η hη
    (G.app (op ⦋0⦌) Y)).1 (isLocal_invertedArrows_rightAdjoint (localization_isLeftAdjoint cone) Y)
  obtain ⟨hFF⟩ := hG.ordinary
  exact ⟨(hFF.preimageIso (X := HomotopyCategory.mk Y)
    (Y := HomotopyCategory.mk ((G ≫ L).app (op ⦋0⦌) Y))
    (@asIso _ _ _ _ (HomotopyCategory.homMk (η.component (G.app (op ⦋0⦌) Y))) h)).symm⟩

include hκ in
theorem hasSmallKappaFilteredColimits_localPresheaves :
    HasSmallKappaFilteredColimits.{u + 1, u, u} (localPresheaves cone : SSet.{u + 1}) κ where
  quasicategory := inferInstance
  isRegular := hκ
  exists_colimit _ d := admitsSmallColimits_localPresheaves cone d

include hκ hshape in
/-- The domain of each relation is `κ`-compact: it is a `κ`-small colimit of representables. -/
theorem isKappaCompactObject_edgeSource_relation (a : ι) :
    IsKappaCompactObject.{u + 1, u, u} κ (edgeSource (relation cone a)) := by
  rw [relation, edgeSource_yonedaEquiv_symm, simplicialUndercategoryProjection_app_vertex]
  let q := simplicialUndercategoryVertexEquiv _ (relationData cone a).colimit
  have hq : IsColimitDiagram q.val :=
    (isInfinityColimit_iff_isColimitDiagram _ _).1 (relationData cone a).isColimit
  refine IsKappaCompactObject.of_isColimitDiagram_isKappaSmall.{u, u + 1, u}
    (hasSmallKappaFilteredColimits_presheaves hκ)
    ((isKappaSmall_ulift_iff (shape a) κ).2 (hshape a)) q.val hq fun k ↦ ?_
  change IsKappaCompactObject.{u + 1, u, u} κ ((simplicialJoinInl _ Δ[0] ≫ q.val).app (op ⦋0⦌) k)
  rw [q.property]
  exact isKappaCompactObject_comp_yoneda hκ
    (simplicialJoinInl _ _ ≫ IndAmbient.liftCone.{u, u + 1} (cone a)) k

include hκ in
/-- The codomain `j(C_a)` of each relation is `κ`-compact. -/
theorem isKappaCompactObject_edgeTarget_relation (a : ι) :
    IsKappaCompactObject.{u + 1, u, u} κ (edgeTarget (relation cone a)) := by
  rw [relation, edgeTarget_yonedaEquiv_symm, simplicialUndercategoryProjection_app_vertex,
    Equiv.apply_symm_apply]
  change IsKappaCompactObject.{u + 1, u, u} κ (SSet.yonedaEquiv
    ((simplicialJoinInr _ _ ≫ IndAmbient.liftCone.{u, u + 1} (cone a)) ≫ printedYonedaEmbedding C))
  rw [SSet.yonedaEquiv_comp]
  exact isKappaCompactObject_yonedaVertex hκ
    (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ IndAmbient.liftCone.{u, u + 1} (cone a))).down

include hκ hshape in
/-- `S`-local presheaves are stable under small `κ`-filtered colimits. -/
theorem isLocal_relations_colimitApex {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hK : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ presheaves C) (hc : IsColimitDiagram c)
    (hBase : ∀ k : K _⦋0⦌,
      IsLocal (relations cone) ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) :
    IsLocal (relations cone) (colimitConeApex c) := by
  rintro _ ⟨a, rfl⟩
  exact isLocal_colimitApex_of_isKappaCompactObject
    (isKappaCompactObject_edgeSource_relation hκ cone hshape a)
    (isKappaCompactObject_edgeTarget_relation hκ cone a) hK c hc fun k ↦ hBase k _ ⟨a, rfl⟩

include hκ hshape in
/-- The inclusion `X ⊆ P(C)` preserves small `κ`-filtered colimits. -/
theorem isSmallKappaContinuous_localPresheaves_ι :
    IsSmallKappaContinuous.{u + 1, u, u} (localPresheaves cone).ι κ := by
  refine (isSmallKappaContinuous_of_localObjects_stable (localization_isLeftAdjoint cone)
    (isFullyFaithful_fullSubcategory_ι _) (printedPresheaves_admitsSmallColimits C) hκ ?_).1
  intro K _ hK c hc hBase
  have hS := isLocal_relations_colimitApex hκ cone hshape hK c hc fun k f hf ↦
    hBase k f (relations_subset_invertedArrows cone hf)
  exact isLocal_invertedArrows_rightAdjoint (localization_isLeftAdjoint cone)
    ⟨colimitConeApex c, (mem_fullSubcategory_obj_zero _ _).2 hS⟩

include hκ hshape in
/-- The reflection carries `κ`-compact presheaves to `κ`-compact objects of `X`. -/
theorem isKappaCompactObject_localization {x : (presheaves C) _⦋0⦌}
    (hx : IsKappaCompactObject.{u + 1, u, u} κ x) :
    IsKappaCompactObject.{u + 1, u, u} κ ((localization cone).app (op ⦋0⦌) x) :=
  (localization_isLeftAdjoint cone).isKappaCompactObject_image
    (isSmallKappaContinuous_localPresheaves_ι hκ cone hshape) hx

include hκ in
/-- There is a small family `W` of `κ`-compact presheaves such that every `κ`-compact object of `X`
is a retract of the reflection of a member of `W`. The family is the small subcategory of
`κ`-compact presheaves exhibiting `P(C)` as `κ`-accessible (HTT Example 5.4.2.7). -/
theorem exists_small_retract_localization [C.Quasicategory] :
    ∃ (J : Type u) (W : J → (presheaves C) _⦋0⦌),
      (∀ j, IsKappaCompactObject.{u + 1, u, u} κ (W j)) ∧
      ∀ Y : (localPresheaves cone : SSet.{u + 1}) _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ Y →
        ∃ j, Nonempty (Retract (HomotopyCategory.mk Y)
          (HomotopyCategory.mk ((localization cone).app (op ⦋0⦌) (W j)))) := by
  let L := localization cone
  let G := (localPresheaves cone).ι
  obtain ⟨-, B, _, hB, f, -, hfc, hgen⟩ := isKappaAccessibleQuasicategory_printedPresheaves C hκ
  have : Small.{u} (B _⦋0⦌) := hB (op ⦋0⦌)
  let b : Shrink.{u} (B _⦋0⦌) ≃ B _⦋0⦌ := (equivShrink _).symm
  refine ⟨Shrink.{u} (B _⦋0⦌), fun j ↦ f.app (op ⦋0⦌) (b j), fun j ↦ hfc _, fun Y hY ↦ ?_⟩
  obtain ⟨N, hN, hfilt, d, c, hd, hc, ⟨e₀⟩⟩ := hgen (G.app (op ⦋0⦌) Y)
  have hcL : IsColimitDiagram (c ≫ L) := (localization_isLeftAdjoint cone).isColimitDiagram_comp c hc
  obtain ⟨e⟩ := nonempty_iso_localization_ι cone Y
  let x := SSet.yonedaEquiv (simplicialRightConePoint.app N ≫ c ≫ L)
  have hx : x = L.app (op ⦋0⦌) (c.app (op ⦋0⦌) (simplicialRightConeVertex N)) := rfl
  let e' : HomotopyCategory.mk x ≅ HomotopyCategory.mk Y :=
    eqToIso (congrArg HomotopyCategory.mk hx) ≪≫ (SSet.mapHomotopyCategory L).mapIso e₀ ≪≫ e
  have hcomp : IsKappaCompactObject.{u + 1, u, u} κ x := IsKappaCompactObject.of_iso e'.symm hY
  have hy : simplicialRightConePoint.app N ≫ c ≫ L = SSet.const x :=
    SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const])
  obtain ⟨n, ⟨r⟩⟩ := hcomp.exists_retract_filteredConeVertex hfilt (c ≫ L) hcL hy
  refine ⟨b.symm (d.app (op ⦋0⦌) n), ⟨(Retract.ofIso e'.symm).trans ?_⟩⟩
  have hbase : (simplicialRightConeDiagram.app N ≫ c ≫ L).app (op ⦋0⦌) n =
      L.app (op ⦋0⦌) (f.app (op ⦋0⦌) (b (b.symm (d.app (op ⦋0⦌) n)))) := by
    rw [Equiv.apply_symm_apply]
    change L.app (op ⦋0⦌) ((simplicialRightConeDiagram.app N ≫ c).app (op ⦋0⦌) n) = _
    rw [hd]
    rfl
  exact r.trans (Retract.ofIso (eqToIso (congrArg HomotopyCategory.mk hbase)))

end Localization

/-! ### The full subcategory `D₀` -/

section Closure

variable {C : SSet.{u}} (κ : Cardinal.{u})
  {ι : Type u} {shape : ι → SSet.{u}} (cone : ∀ a, simplicialRightCone (shape a) ⟶ C)

/-- The objects `L(j(c))` of the localization. -/
def IsGenerator (y : (localPresheaves cone : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ c : C _⦋0⦌, y = (printedYonedaEmbedding C ≫ localization cone).app (op ⦋0⦌) (ULift.up c)

/-- The objects of `D₀`: the smallest collection containing each `L(j(c))` and stable under
`κ`-small colimits in `X`. -/
abbrev closureVertices : (localPresheaves cone : SSet.{u + 1}) _⦋0⦌ → Prop :=
  kappaColimitClosure κ (IsGenerator cone)

/-- The full subcategory `D₀` of `X`. -/
abbrev closureSubcategory : (localPresheaves cone : SSet.{u + 1}).Subcomplex :=
  vertexSubcategory (closureVertices κ cone)

variable {κ} (hκ : κ.IsRegular) (hshape : ∀ a, HasCardinalLT (shape a).N κ)

include hκ hshape in
/-- `D₀` consists of `κ`-compact objects of `X`. -/
theorem isKappaCompactObject_of_closureVertices {y : (localPresheaves cone : SSet.{u + 1}) _⦋0⦌}
    (hy : closureVertices κ cone y) : IsKappaCompactObject.{u + 1, u, u} κ y := by
  refine kappaColimitClosure_minimal (Q := fun y ↦ IsKappaCompactObject.{u + 1, u, u} κ y)
    ?_ ?_ hy
  · rintro _ ⟨c, rfl⟩
    exact isKappaCompactObject_localization hκ cone hshape (isKappaCompactObject_yonedaVertex hκ c)
  · intro K hK c hc hk
    exact IsKappaCompactObject.of_isColimitDiagram_isKappaSmall.{u, u + 1, u}
      (hasSmallKappaFilteredColimits_localPresheaves hκ cone) hK c hc hk

include hκ hshape in
/-- A small family meets every isomorphism class of `D₀`. -/
theorem exists_small_closure_representatives [C.Quasicategory] :
    ∃ (I : Type u) (V : I → (closureSubcategory κ cone : SSet.{u + 1}) _⦋0⦌),
      ∀ z, ∃ i, Nonempty (HomotopyCategory.mk (V i) ≅ HomotopyCategory.mk z) := by
  let L := localization cone
  let X := localPresheaves cone
  let D₀ := closureSubcategory κ cone
  obtain ⟨J, W, -, hAll⟩ := exists_small_retract_localization hκ cone
  let Q : (presheaves C) _⦋0⦌ → Prop := fun z ↦
    ∃ h : z ∈ X.obj (op ⦋0⦌), closureVertices κ cone ⟨z, h⟩
  have hQ (z) (hz : Q z) : ∃ j, Nonempty (Retract (HomotopyCategory.mk z)
      (HomotopyCategory.mk (X.ι.app (op ⦋0⦌) (L.app (op ⦋0⦌) (W j))))) := by
    obtain ⟨h, hcl⟩ := hz
    obtain ⟨j, ⟨r⟩⟩ := hAll ⟨z, h⟩ (isKappaCompactObject_of_closureVertices cone hκ hshape hcl)
    exact ⟨j, ⟨r.map (SSet.mapHomotopyCategory X.ι)⟩⟩
  obtain ⟨I, V, hVQ, hVall⟩ := exists_small_representatives_of_retracts C _ Q hQ
  choose hVX hVD using hVQ
  let V' (i : I) : (D₀ : SSet.{u + 1}) _⦋0⦌ :=
    ⟨⟨V i, hVX i⟩, (mem_vertexSubcategory_obj_zero _ _).2 (hVD i)⟩
  refine ⟨I, V', fun z ↦ ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := hVall z.val.val ⟨z.val.property, (mem_vertexSubcategory_obj_zero _ _).1 z.property⟩
  obtain ⟨hX⟩ := (isFullyFaithful_fullSubcategory_ι (localObjectProperty (relations cone))).ordinary
  obtain ⟨hD⟩ := (isFullyFaithful_fullSubcategory_ι
    (fun z ↦ closureVertices κ cone (HomotopyCategory.objEquiv z))).ordinary
  exact ⟨i, ⟨hD.preimageIso (X := HomotopyCategory.mk (V' i)) (Y := HomotopyCategory.mk z)
    (hX.preimageIso (X := HomotopyCategory.mk (V' i).val) (Y := HomotopyCategory.mk z.val) e)⟩⟩

include hκ hshape in
/-- `D₀` has a model in `SSet.{u}`. -/
theorem exists_smallModel_closureSubcategory [C.Quasicategory] :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory)
      (i : IndAmbient.lift.{u, u + 1}.obj D ⟶ (closureSubcategory κ cone : SSet.{u + 1})),
      SSet.categoricalEquivalences i := by
  obtain ⟨I, V, hV⟩ := exists_small_closure_representatives cone hκ hshape
  let X := localPresheaves cone
  let D₀ := closureSubcategory κ cone
  let : FunctorToTypes.Small.{u} (rangeSubcategory V : SSet.{u + 1}) :=
    small_rangeSubcategory_of_mono (D₀.ι ≫ X.ι) V
      (small_printedPresheaf_simplices_fixed_vertices C)
  exact exists_smallModel V hV

end Closure

end

end HigherToposTheory.ColimitCompletion
