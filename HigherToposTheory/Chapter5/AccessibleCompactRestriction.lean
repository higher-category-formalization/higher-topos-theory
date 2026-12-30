module

public import HigherToposTheory.Chapter5.AccessibleCoproducts
import HigherToposTheory.Chapter5.AccessibleFunctorCategories
public import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations

import HigherToposTheory.Chapter2.UndercategoryFiberFullFaithfulness
import HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter5.IndKanExtension
import HigherToposTheory.Chapter5.SmallFilteredIdempotentCompleteness
import HigherToposTheory.Chapter5.SmallIdempotentCompletion
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Compact-object restriction equivalence on `κ`-accessible functor categories (toward HTT 5.4.2.17)

Establishes the compact-object restriction machinery needed for
[HTT Proposition 5.4.2.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=445)
(April 9, 2017, printed p. 427; Hub `#4067`), built directly on top of the canonical
`HigherToposTheory.IsIndKappaAccessible` (HTT Definition 5.4.2.1) and `IsSmallKappaContinuous`
(HTT Definition 5.4.2.5):

1. **Idempotent-completion presentation of `Ind_κ(C₀)^κ`**: for every `u`-small quasicategory `C₀`
   and regular cardinal `κ : Cardinal.{u}`, the factored Yoneda map
   `indYonedaToCompact C₀ hκ : C₀↑ ⟶ Ind_κ(C₀)^κ` satisfies `IsIdempotentCompletion`.
2. **Essential smallness and idempotent completeness of `C^κ`**: for every `C` satisfying
   `HigherToposTheory.IsIndKappaAccessible C κ`, the subcategory `kappaCompactObjects C κ`
   is essentially `u`-small and idempotent complete.
3. **Restriction equivalence `Fun^{Acc_κ}(C, D) ⟶ Fun(C^κ, D^κ)`**: for `κ`-accessible `C` and any
   `D` admitting `u`-small `κ`-filtered colimits, restricting `κ`-continuous `κ`-compact-preserving
   functors `C ⟶ D` to `C^κ ⟶ D^κ` (`accKappaRestrict κ C D`) is a categorical equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.AccessibleLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Invariance of `κ`-filtered colimits, `κ`-continuity, and `κ`-compact vertices -/

/-- A functor preserves `κ`-compact vertices when it sends each `κ`-compact vertex to a `κ`-compact
vertex. -/
@[expose]
def PreservesKappaCompactObjects {C D : SSet.{u}} (κ : Cardinal.{v}) (f : C ⟶ D) : Prop :=
  ∀ x : C _⦋0⦌, IsKappaCompactObject.{u, v, w} κ x →
    IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) x)

/-- The subcomplex of `Fun(C, D)` whose vertices are `κ`-continuous functors preserving `κ`-compact
vertices. -/
abbrev accKappaFunctorCategory (κ : Cardinal.{u}) (C D : SSet.{u + 1}) :
    ((ihom C).obj D).Subcomplex :=
  fullSubcategory ((ihom C).obj D) fun f ↦
    let F := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv f)
    IsSmallKappaContinuous.{u + 1, u, u} F κ ∧ PreservesKappaCompactObjects.{u + 1, u, u} κ F

theorem quasicategory_kappaCompactObjects (C : SSet.{u}) [C.Quasicategory] (κ : Cardinal.{v}) :
    (kappaCompactObjects.{u, v, w} C κ : SSet.{u}).Quasicategory := by
  unfold kappaCompactObjects
  infer_instance

theorem isFullyFaithful_of_categoricalEquivalences {A B : SSet.{u}}
    {f : A ⟶ B} (hf : categoricalEquivalences f) :
    SimplicialMap.IsFullyFaithful f :=
  ((SimplicialFunctor.isGeometricEquivalence_iff (coherentRealization.map f)).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2 hf)).1

theorem isFullyFaithful_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  intro x y
  have : IsIso (simplicialGeometricWeakEquivalences.Q.map ((coherentRealization.map f).map x y)) :=
    hf x y
  have : IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y))) := hg _ _
  change IsIso (simplicialGeometricWeakEquivalences.Q.map ((coherentRealization.map (f ≫ g)).map x y))
  rw [coherentRealization.map_comp]
  change IsIso (simplicialGeometricWeakEquivalences.Q.map
    ((coherentRealization.map f).map x y ≫
      (coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y)))
  rw [Functor.map_comp]
  infer_instance

theorem isFullyFaithful_of_comp_right {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hg : SimplicialMap.IsFullyFaithful g) (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) :
    SimplicialMap.IsFullyFaithful f := by
  intro x y
  have h1 : IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map (f ≫ g)).map x y)) := hfg x y
  rw [coherentRealization.map_comp] at h1
  change IsIso (simplicialGeometricWeakEquivalences.Q.map
    ((coherentRealization.map f).map x y ≫
      (coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y))) at h1
  rw [Functor.map_comp] at h1
  have : IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y))) := hg _ _
  exact IsIso.of_isIso_comp_right _
    (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y)))

theorem isIdempotentComplete_of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {e : C ⟶ D} (he : categoricalEquivalences e) (hC : IsIdempotentComplete C) :
    IsIdempotentComplete D := by
  have hColC := ((isIdempotentComplete_tfae (C := C)).out 1 2).1 hC
  exact ((isIdempotentComplete_tfae (C := D)).out 2 1).1 fun F ↦
    exists_colimitDiagram_of_categoricalEquivalences he hColC F

theorem isEssentiallySmallQuasicategory_of_categoricalEquivalences
    {C D : SSet.{u}} {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : IsEssentiallySmallQuasicategory.{v} C) :
    IsEssentiallySmallQuasicategory.{v} D := by
  obtain ⟨B, hSmall, hQ, f, hf⟩ := hC
  exact ⟨B, hSmall, hQ, f ≫ e, categoricalEquivalences.comp_mem _ _ hf he⟩

private theorem hasSmallKappaFilteredColimits_of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    HasSmallKappaFilteredColimits.{u, v, w} D κ where
  quasicategory := inferInstance
  isRegular := hC.isRegular
  exists_colimit hK d :=
    exists_colimitDiagram_of_categoricalEquivalences he (fun d' ↦ hC.exists_colimit hK d') d

theorem hasSmallKappaFilteredColimits_isIdempotentComplete
    {C : SSet.{u + 1}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, v, u} C κ) :
    IsIdempotentComplete C := by
  let : C.Quasicategory := hC.quasicategory
  apply ((isIdempotentComplete_tfae (C := C)).out 2 1).1
  intro F
  have hSmallIdem : FunctorToTypes.Small.{u} Idem.{u + 1} := by
    intro d
    let e := (liftedIdemIso.{u + 1, u}.app d).toEquiv
    exact @small_of_surjective (Idem.{u}.obj d) _ _
      (fun x ↦ e (ULift.up x)) (fun y ↦ ⟨(e.symm y).down, e.apply_symm_apply y⟩)
  exact hC.exists_colimit (isKappaFiltered_idem hC.isRegular) F

theorem isSmallKappaContinuous_iff_of_areHomotopic
    {C D : SSet.{u}} {κ : Cardinal.{v}} {f g : C ⟶ D} (hfg : AreHomotopic f g) :
    IsSmallKappaContinuous.{u, v, w} f κ ↔ IsSmallKappaContinuous.{u, v, w} g κ :=
  ⟨AccessibleFunctors.isSmallKappaContinuous_of_areHomotopic hfg,
    AccessibleFunctors.isSmallKappaContinuous_of_areHomotopic hfg.symm⟩

theorem areHomotopic_vertexIso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f g : C ⟶ D} (hfg : AreHomotopic f g) (x : C _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (g.app (op ⦋0⦌) x)) := by
  obtain ⟨iso⟩ := hfg
  let ev := evalAtVertex x D
  have hv (k : C ⟶ D) :
      ev.app (op ⦋0⦌) (functionSpaceVertexEquiv C D k) = k.app (op ⦋0⦌) x :=
    evalAtVertex_functionSpaceVertexEquiv k x
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hv f).symm) ≪≫
    (SSet.mapHomotopyCategory ev).mapIso iso ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hv g))⟩

theorem isKappaCompactObject_of_iso {C : SSet.{u}} {κ : Cardinal.{v}}
    {x y : C _⦋0⦌} (h : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hy : IsKappaCompactObject.{u, v, w} κ y) :
    IsKappaCompactObject.{u, v, w} κ x :=
  IsKappaCompactObject.of_retract ⟨h.hom, h.inv, h.hom_inv_id⟩ hy

theorem preservesKappaCompactObjects_id {C : SSet.{u}} (κ : Cardinal.{v}) :
    PreservesKappaCompactObjects.{u, v, w} κ (𝟙 C) :=
  fun _ hx ↦ hx

theorem preservesKappaCompactObjects_comp {C D E : SSet.{u}} {κ : Cardinal.{v}}
    {f : C ⟶ D} {g : D ⟶ E}
    (hf : PreservesKappaCompactObjects.{u, v, w} κ f)
    (hg : PreservesKappaCompactObjects.{u, v, w} κ g) :
    PreservesKappaCompactObjects.{u, v, w} κ (f ≫ g) :=
  fun x hx ↦ hg _ (hf x hx)

theorem preservesKappaCompactObjects_iff_of_areHomotopic
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {f g : C ⟶ D} (hfg : AreHomotopic f g) :
    PreservesKappaCompactObjects.{u, v, w} κ f ↔ PreservesKappaCompactObjects.{u, v, w} κ g := by
  constructor
  · intro hf x hx
    obtain ⟨iso⟩ := areHomotopic_vertexIso hfg x
    exact isKappaCompactObject_of_iso iso.symm (hf x hx)
  · intro hg x hx
    obtain ⟨iso⟩ := areHomotopic_vertexIso hfg x
    exact isKappaCompactObject_of_iso iso (hg x hx)

private theorem isKappaCompactObject_of_categoricalEquivalences_map
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ)
    {x : C _⦋0⦌} (hex : IsKappaCompactObject.{u, v, w} κ (e.app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{u, v, w} κ x := by
  let px := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)
  let pex := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) (e.app (op ⦋0⦌) x))
  let P : Over C := Over.mk px
  let Q : Over D := Over.mk pex
  let Q' : Over C := (Over.pullback e).obj Q
  have hpx : leftFibrations px :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hpex : leftFibrations pex :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hQ' : leftFibrations Q'.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pex e) hpex
  have hComp : 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const x ≫ e = SSet.const (e.app (op ⦋0⦌) x) := by
    rw [Category.id_comp, SSet.const_comp]
  let φ : P ⟶ Q' :=
    Over.homMk
      (pullback.lift (simplicialUndercategoryChange (SSet.const x) (𝟙 _) e hComp) px
        (simplicialUndercategoryChange_projection _ _ _ _))
      (pullback.lift_snd _ _ _)
  have hZig : LeftFibrationCovariantZigzag P Q' := by
    apply LeftFibrationCovariantZigzag.of_vertexFibres φ hpx hQ'
    intro v
    let y : C _⦋0⦌ := SSet.yonedaEquiv v
    let e₂ : ((Over.pullback v).obj Q').left ≅
        simplicialUndercategoryFiber (SSet.const (e.app (op ⦋0⦌) x)) (v ≫ e) :=
      ((IsPullback.of_hasPullback (pullback.snd pex e) v).paste_horiz
        (IsPullback.of_hasPullback pex e)).isoPullback
    have hNat : ((Over.pullback v).map φ).left ≫ e₂.hom =
        simplicialUndercategoryFiberChange (SSet.const x) (𝟙 _) e hComp v rfl := by
      apply pullback.hom_ext
      · change pullback.lift _ _ _ ≫
          ((IsPullback.of_hasPullback (pullback.snd pex e) v).paste_horiz
            (IsPullback.of_hasPullback pex e)).isoPullback.hom ≫ pullback.fst _ _ = _
        rw [IsPullback.isoPullback_hom_fst, pullback.lift_fst_assoc, Category.assoc,
          show φ.left ≫ pullback.fst pex e = simplicialUndercategoryChange (SSet.const x) (𝟙 _) e hComp
            from pullback.lift_fst _ _ _,
          simplicialUndercategoryFiberChange_fst]
        rfl
      · change pullback.lift _ _ _ ≫
          ((IsPullback.of_hasPullback (pullback.snd pex e) v).paste_horiz
            (IsPullback.of_hasPullback pex e)).isoPullback.hom ≫ pullback.snd _ _ = _
        rw [IsPullback.isoPullback_hom_snd, pullback.lift_snd,
          simplicialUndercategoryFiberChange_snd]
        rfl
    have hWeq : simplicialGeometricWeakEquivalences
        (simplicialUndercategoryFiberChange (SSet.const x) (𝟙 _) e hComp v rfl) := by
      apply simplicialGeometricWeakEquivalences_of_homotopyInverse
      rw [hasSimplicialHomotopyInverse_simplicialUndercategoryPointFiberChange_iff,
        leftMappingSpacePostcomp_eq_leftMappingSpaceMap, SSet.yonedaEquiv_const]
      apply (hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap e x y).2
      exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap e).1
        (isFullyFaithful_of_categoricalEquivalences he) x y
    exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ e₂.hom).1
      (hNat.symm ▸ hWeq)
  have hQCompact : IsKappaCompactLeftFibration.{u, v, w} κ Q :=
    (isKappaCompactObject_iff_isKappaCompactLeftFibration _).1 hex
  have hQ'Compact : IsKappaCompactLeftFibration.{u, v, w} κ Q' :=
    hQCompact.baseChange (AccessibleFunctors.isSmallKappaContinuous_of_categoricalEquivalences hC he)
  exact (isKappaCompactObject_iff_isKappaCompactLeftFibration _).2
    ((hZig.isKappaCompactLeftFibration_iff hpx hQ').2 hQ'Compact)

theorem isKappaCompactObject_map_iff_of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (x : C _⦋0⦌) :
    IsKappaCompactObject.{u, v, w} κ (e.app (op ⦋0⦌) x) ↔
      IsKappaCompactObject.{u, v, w} κ x := by
  constructor
  · exact isKappaCompactObject_of_categoricalEquivalences_map he hC
  · intro hx
    obtain ⟨g, hge, heg⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
    have hg : categoricalEquivalences g :=
      (categoricalEquivalences_iff_exists_inverse g).2 ⟨e, heg, hge⟩
    have hD : HasSmallKappaFilteredColimits.{u, v, w} D κ :=
      hasSmallKappaFilteredColimits_of_categoricalEquivalences he hC
    obtain ⟨iso⟩ := areHomotopic_vertexIso ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hge) x
    have hgx : IsKappaCompactObject.{u, v, w} κ (g.app (op ⦋0⦌) (e.app (op ⦋0⦌) x)) :=
      isKappaCompactObject_of_iso iso hx
    exact isKappaCompactObject_of_categoricalEquivalences_map hg hD hgx

theorem preservesKappaCompactObjects_of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    PreservesKappaCompactObjects.{u, v, w} κ e :=
  fun x hx ↦ (isKappaCompactObject_map_iff_of_categoricalEquivalences he hC x).2 hx

/-- Induced morphism on `κ`-compact full subcategories for a `κ`-compact-preserving functor. -/
def kappaCompactObjectsMap {C D : SSet.{u}} {κ : Cardinal.{v}} (f : C ⟶ D)
    (hf : PreservesKappaCompactObjects.{u, v, w} κ f) :
    (kappaCompactObjects.{u, v, w} C κ : SSet.{u}) ⟶
      (kappaCompactObjects.{u, v, w} D κ : SSet.{u}) :=
  Subcomplex.lift ((kappaCompactObjects.{u, v, w} C κ).ι ≫ f)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      hf x.val ((mem_kappaCompactObjects_obj_zero x.val).1 x.property))

@[reassoc (attr := simp)]
theorem kappaCompactObjectsMap_ι {C D : SSet.{u}} {κ : Cardinal.{v}} (f : C ⟶ D)
    (hf : PreservesKappaCompactObjects.{u, v, w} κ f) :
    kappaCompactObjectsMap.{u, v, w} f hf ≫ (kappaCompactObjects.{u, v, w} D κ).ι =
      (kappaCompactObjects.{u, v, w} C κ).ι ≫ f :=
  Subcomplex.lift_ι _ _

theorem categoricalEquivalences_kappaCompactObjectsMap
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    categoricalEquivalences (kappaCompactObjectsMap.{u, v, w} e
      (preservesKappaCompactObjects_of_categoricalEquivalences he hC)) := by
  let : (kappaCompactObjects.{u, v, w} C κ : SSet.{u}).Quasicategory :=
    quasicategory_kappaCompactObjects C κ
  let : (kappaCompactObjects.{u, v, w} D κ : SSet.{u}).Quasicategory :=
    quasicategory_kappaCompactObjects D κ
  let f := kappaCompactObjectsMap.{u, v, w} e
    (preservesKappaCompactObjects_of_categoricalEquivalences he hC)
  have hff : SimplicialMap.IsFullyFaithful f := by
    have heff := isFullyFaithful_of_categoricalEquivalences he
    have hComp : SimplicialMap.IsFullyFaithful ((kappaCompactObjects.{u, v, w} C κ).ι ≫ e) :=
      isFullyFaithful_comp (isFullyFaithful_fullSubcategory_ι _) heff
    rw [← kappaCompactObjectsMap_ι e (preservesKappaCompactObjects_of_categoricalEquivalences he hC)] at hComp
    exact isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcategory_ι _) hComp
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).2
  refine ⟨⟨fun y ↦ ?_⟩,
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).1 hff⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  have hesse := (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse e).1 he |>.1
  obtain ⟨x₀, ⟨iso⟩⟩ := hesse.mem_essImage (HomotopyCategory.mk y.val)
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x₀
  have hx : IsKappaCompactObject.{u, v, w} κ x := by
    apply (isKappaCompactObject_map_iff_of_categoricalEquivalences he hC x).1
    exact isKappaCompactObject_of_iso iso ((mem_kappaCompactObjects_obj_zero y.val).1 y.property)
  let x' : (kappaCompactObjects.{u, v, w} C κ : SSet.{u}) _⦋0⦌ :=
    ⟨x, (mem_kappaCompactObjects_obj_zero x).2 hx⟩
  have hFull := (isFullyFaithful_fullSubcategory_ι (C := D)
    (fun X ↦ IsKappaCompactObject.{u, v, w} κ (HomotopyCategory.objEquiv X))).ordinary.some
  refine ⟨HomotopyCategory.mk x', ⟨hFull.preimageIso iso⟩⟩

/-- Every `κ`-accessible quasicategory (`HigherToposTheory.IsIndKappaAccessible`) admits `u`-small
`κ`-filtered colimits. -/
theorem isIndKappaAccessible_hasSmallKappaFilteredColimits {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hC : HigherToposTheory.IsIndKappaAccessible.{u} C κ) :
    HasSmallKappaFilteredColimits.{u + 1, u, u} C κ :=
  hC.isKappaAccessibleQuasicategory.1

/-- Every `κ`-accessible quasicategory (`HigherToposTheory.IsIndKappaAccessible`) is idempotent
complete. -/
theorem isIndKappaAccessible_isIdempotentComplete {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hC : HigherToposTheory.IsIndKappaAccessible.{u} C κ) :
    IsIdempotentComplete C :=
  hasSmallKappaFilteredColimits_isIdempotentComplete
    (isIndKappaAccessible_hasSmallKappaFilteredColimits hC)

/-! ### Section 2: `Ind_κ(C₀)^κ` as idempotent completion of `C₀↑` (HTT Lemma 5.4.2.4) -/

section ConeLegFactoring

private abbrev underProj {C : SSet.{u}} (x : C _⦋0⦌) :=
  simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)

private abbrev underJoin {C : SSet.{u}} (x : C _⦋0⦌) (S : SSet.{u}) :=
  simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) x) S

private abbrev coneBase (K : SSet.{u}) := simplicialRightConeDiagram.app K
private abbrev conePoint (K : SSet.{u}) := simplicialRightConePoint.app K

private theorem joinPoints_src :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  rw [HigherToposTheory.simplicialJoinStdIso_inl]
  exact congrArg stdSimplex.map (by decide)

private theorem joinPoints_tgt :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  rw [HigherToposTheory.simplicialJoinStdIso_inr]
  exact congrArg stdSimplex.map (by decide)

private def underArrow {C : SSet.{u}} {x y : C _⦋0⦌}
    (a : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x))
    (ha : a ≫ underProj x = SSet.const y) : C.Edge x y := by
  let b := (simplicialJoinStdIso.{u} 0 0).inv ≫ (underJoin x _ a).val
  have hl : stdSimplex.δ (1 : Fin 2) ≫ b = SSet.const x := by
    unfold b
    rw [← joinPoints_src, Category.assoc, Iso.hom_inv_id_assoc]
    exact (underJoin x _ a).property
  have hr : stdSimplex.δ (0 : Fin 2) ≫ b = SSet.const y := by
    unfold b
    rw [← joinPoints_tgt, Category.assoc, Iso.hom_inv_id_assoc,
      ← simplicialUndercategoryProjection_homEquiv]
    exact ha
  exact Edge.mk (SSet.yonedaEquiv b)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hl, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hr, SSet.yonedaEquiv_const])

private theorem prefixedPointCoface (i : Fin 2) :
    stdSimplex.δ.{u} i.succ ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) := by
  have hi : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ i.succ := by
    fin_cases i <;> decide
  have h := HigherToposTheory.simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  rw [CategoryTheory.Functor.map_id, hi] at h
  change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) ≫
      (simplicialJoinStdIso.{u} 0 1).hom = (simplicialJoinStdIso.{u} 0 0).hom ≫
        stdSimplex.δ i.succ at h
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h, Iso.inv_hom_id_assoc]

private theorem prefixedPointFreeEdge :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, HigherToposTheory.simplicialJoinStdIso_inr]
  exact congrArg stdSimplex.map (by decide)

private def underArrow_triangle {C : SSet.{u}} {x y z : C _⦋0⦌}
    (l : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x))
    (r : C.Edge y z)
    (h : l ≫ underProj x = SSet.yonedaEquiv.symm r.edge)
    (h₀ : (stdSimplex.δ (1 : Fin 2) ≫ l) ≫ underProj x = SSet.const y)
    (h₁ : (stdSimplex.δ (0 : Fin 2) ≫ l) ≫ underProj x = SSet.const z) :
    Edge.CompStruct (underArrow (stdSimplex.δ (1 : Fin 2) ≫ l) h₀) r
      (underArrow (stdSimplex.δ (0 : Fin 2) ≫ l) h₁) := by
  let b := (underJoin x _ l).val
  let t := (simplicialJoinStdIso.{u} 0 1).inv ≫ b
  refine ⟨SSet.yonedaEquiv t, ?_, ?_, ?_⟩
  · change C.δ ((1 : Fin 2).succ) (SSet.yonedaEquiv t) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, prefixedPointCoface,
      Category.assoc, ← simplicialUndercategoryHomEquiv_naturality]
    rfl
  · change C.δ (0 : Fin 3) (SSet.yonedaEquiv t) = r.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, prefixedPointFreeEdge]
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ (underJoin x _ l).val) = _
    rw [← simplicialUndercategoryProjection_homEquiv, h, Equiv.apply_symm_apply]
  · change C.δ ((0 : Fin 2).succ) (SSet.yonedaEquiv t) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, prefixedPointCoface,
      Category.assoc, ← simplicialUndercategoryHomEquiv_naturality]
    rfl

private theorem idEdge_probe {C : SSet.{u}} (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id x).edge = (SSet.const x : Δ[1] ⟶ C) := by
  rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]

private def underPointOfEdge {C : SSet.{u}} {x y : C _⦋0⦌} (g : C.Edge x y) :
    (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x) :=
  (underJoin x _).symm ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm g.edge, by
    rw [← Category.assoc, joinPoints_src, stdSimplex.δ_comp_yonedaEquiv_symm, g.src_eq,
      SSet.yonedaEquiv_symm_zero]⟩

private theorem underPointOfEdge_projection {C : SSet.{u}} {x y : C _⦋0⦌} (g : C.Edge x y) :
    underPointOfEdge g ≫ underProj x = (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) := by
  rw [simplicialUndercategoryProjection_homEquiv]
  change simplicialJoinInr _ _ ≫ ((underJoin x _) ((underJoin x _).symm _)).val = _
  rw [Equiv.apply_symm_apply, ← Category.assoc, joinPoints_tgt,
    stdSimplex.δ_comp_yonedaEquiv_symm, g.tgt_eq, SSet.yonedaEquiv_symm_zero]

private theorem underArrow_pointOfEdge {C : SSet.{u}} {x y : C _⦋0⦌} (g : C.Edge x y) :
    underArrow (underPointOfEdge g) (underPointOfEdge_projection g) = g := by
  apply Edge.ext
  change SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
    ((underJoin x _) ((underJoin x _).symm _)).val) = _
  rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

private def coneLegMap {K : SSet.{u}} (k : K _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K :=
  (simplicialJoinStdIso.{u} 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.const (X := Δ[0]) k ×ₘ 𝟙 (Δ[0] : SSet.{u}))

private theorem coneLegMap_src {K : SSet.{u}} (k : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ coneLegMap k = SSet.const k ≫ coneBase K := by
  rw [coneLegMap, ← joinPoints_src, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialJoinInl_naturality]
  rfl

private theorem coneLegMap_tgt {K : SSet.{u}} (k : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ coneLegMap k = conePoint K := by
  rw [coneLegMap, ← joinPoints_tgt, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialJoinInr_naturality, Category.id_comp]
  rfl

private def coneLeg {K C : SSet.{u}} {x : C _⦋0⦌} (c : simplicialRightCone K ⟶ C)
    (hc : conePoint K ≫ c = SSet.const x) (k : K _⦋0⦌) :
    C.Edge ((coneBase K ≫ c).app (op ⦋0⦌) k) x :=
  Edge.mk (SSet.yonedaEquiv (coneLegMap k ≫ c))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, coneLegMap_src,
      Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, coneLegMap_tgt, hc,
      SSet.yonedaEquiv_const])

private def apexArrowClass {C V : SSet.{u}} (x y : C _⦋0⦌)
    (f : V ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x))
    (hf : f ≫ underProj x = SSet.const y) :
    π₀ V → (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :=
  π₀.lift (fun v ↦ HomotopyCategory.homMk (underArrow (SSet.const v ≫ f)
      (by rw [Category.assoc, hf, SSet.comp_const]))) (by
    intro v w e
    let l := SSet.yonedaEquiv.symm e.edge ≫ f
    have h₀ : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const v ≫ f := by
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
        SSet.yonedaEquiv_symm_zero]
    have h₁ : stdSimplex.δ (0 : Fin 2) ≫ l = SSet.const w ≫ f := by
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
        SSet.yonedaEquiv_symm_zero]
    have h := underArrow_triangle l (Edge.id y)
      (by rw [Category.assoc, hf, SSet.comp_const, idEdge_probe])
      (by rw [h₀, Category.assoc, hf, SSet.comp_const])
      (by rw [h₁, Category.assoc, hf, SSet.comp_const])
    have eq := HomotopyCategory.homMk_comp_homMk h
    simpa only [HomotopyCategory.homMk_id, Category.comp_id, h₀, h₁] using eq)

private theorem factor_along_cone_leg {K C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (c : simplicialRightCone K ⟶ C) (hc : conePoint K ≫ c = SSet.const y)
    (targetEdge : C.Edge x y)
    (hcol : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (underProj x) c) (coneBase K))) :
    ∃ (k : K _⦋0⦌) (i : C.Edge x ((coneBase K ≫ c).app (op ⦋0⦌) k)),
      Nonempty (Edge.CompStruct i (coneLeg c hc k) targetEdge) := by
  let p := underProj x
  let E := pullback p c
  let q : E ⟶ simplicialRightCone K := pullback.snd p c
  let a : E ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x) := pullback.fst p c
  let B := pullback q (coneBase K)
  let V := pullback q (conePoint K)
  let b : B ⟶ E := pullback.fst q (coneBase K)
  let v : V ⟶ E := pullback.fst q (conePoint K)
  have hp := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))
  have hq : leftFibrations q := leftFibrations.of_isPullback (IsPullback.of_hasPullback p c) hp
  have hApex : simplicialGeometricWeakEquivalences v :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _
        (rightAnodyneExtensions_leftFibration_rightCone_apexInclusion q hq))
  have vinj : Function.Injective (mapπ₀ v) :=
    ((isIso_iff_bijective (π₀Functor.map v)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components v hApex)).injective
  have bsurj : Function.Surjective (mapπ₀ b) :=
    ((isIso_iff_bijective (π₀Functor.map b)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components b hcol)).surjective
  let targetE : (Δ[0] : SSet.{u}) ⟶ E :=
    pullback.lift (underPointOfEdge targetEdge) (conePoint K)
      ((underPointOfEdge_projection targetEdge).trans hc.symm)
  have targetEq : targetE ≫ q = conePoint K := pullback.lift_snd _ _ _
  let targetV : (Δ[0] : SSet.{u}) ⟶ V :=
    pullback.lift targetE (𝟙 _) (targetEq.trans (Category.id_comp _).symm)
  obtain ⟨cls, hcls⟩ := bsurj (π₀.mk (SSet.yonedaEquiv targetE))
  obtain ⟨z, rfl⟩ := π₀.mk_surjective cls
  let zE : (Δ[0] : SSet.{u}) ⟶ E := SSet.const z ≫ b
  let k := (pullback.snd q (coneBase K)).app (op ⦋0⦌) z
  have zEq : zE ≫ q = SSet.const k ≫ coneBase K := by
    dsimp only [zE, b]
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.const_comp]
  have sq : CommSq zE (stdSimplex.δ (1 : Fin 2)) q (coneLegMap k) :=
    ⟨zEq.trans (coneLegMap_src k).symm⟩
  let := leftAnodyneExtensions_initialEndpoint q hq
  let l := sq.lift
  have hl₀ : stdSimplex.δ (1 : Fin 2) ≫ l = zE := sq.fac_left
  have hlq : l ≫ q = coneLegMap k := sq.fac_right
  let tE := stdSimplex.δ (0 : Fin 2) ≫ l
  have htE : tE ≫ q = conePoint K := by
    rw [Category.assoc, hlq, coneLegMap_tgt]
    rfl
  let tV : (Δ[0] : SSet.{u}) ⟶ V :=
    pullback.lift tE (𝟙 _) (htE.trans (Category.id_comp _).symm)
  have htclass : π₀.mk (SSet.yonedaEquiv tE) = π₀.mk (SSet.yonedaEquiv zE) := by
    apply Eq.symm
    apply π₀.sound
    refine Edge.mk (SSet.yonedaEquiv l) ?_ ?_
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hl₀]
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
  have hvc : π₀.mk (SSet.yonedaEquiv tV) = π₀.mk (SSet.yonedaEquiv targetV) := by
    apply vinj
    rw [mapπ₀_mk, mapπ₀_mk, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    rw [pullback.lift_fst, pullback.lift_fst, htclass]
    simpa only [zE, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, ← mapπ₀_mk] using hcls
  have ha : (v ≫ a) ≫ p = SSet.const y := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]
    simp only [hc, SSet.comp_const]
  have hl : (l ≫ a) ≫ p = SSet.yonedaEquiv.symm (coneLeg c hc k).edge := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hlq]
    exact (Equiv.symm_apply_apply _ _).symm
  have h₀ : (stdSimplex.δ (1 : Fin 2) ≫ (l ≫ a)) ≫ p =
      SSet.const ((coneBase K ≫ c).app (op ⦋0⦌) k) := by
    rw [Category.assoc, hl, stdSimplex.δ_comp_yonedaEquiv_symm, (coneLeg c hc k).src_eq,
      SSet.yonedaEquiv_symm_zero]
  have h₁ : (stdSimplex.δ (0 : Fin 2) ≫ (l ≫ a)) ≫ p = SSet.const y := by
    rw [Category.assoc, hl, stdSimplex.δ_comp_yonedaEquiv_symm, (coneLeg c hc k).tgt_eq,
      SSet.yonedaEquiv_symm_zero]
  let i := underArrow (stdSimplex.δ (1 : Fin 2) ≫ (l ≫ a)) h₀
  let g := underArrow (stdSimplex.δ (0 : Fin 2) ≫ (l ≫ a)) h₁
  have hg : HomotopyCategory.homMk g = HomotopyCategory.homMk targetEdge := by
    have he := congrArg (apexArrowClass x y (v ≫ a) ha) hvc
    change HomotopyCategory.homMk (underArrow (SSet.const (SSet.yonedaEquiv tV) ≫ v ≫ a) _) =
      HomotopyCategory.homMk (underArrow (SSet.const (SSet.yonedaEquiv targetV) ≫ v ≫ a) _) at he
    have hleft : SSet.const (SSet.yonedaEquiv tV) ≫ v ≫ a = stdSimplex.δ (0 : Fin 2) ≫ (l ≫ a) := by
      rw [← SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv tV), Equiv.symm_apply_apply,
        ← Category.assoc]
      change (tV ≫ pullback.fst q (conePoint K)) ≫ a = _
      rw [pullback.lift_fst, Category.assoc]
    have hright : SSet.const (SSet.yonedaEquiv targetV) ≫ v ≫ a = underPointOfEdge targetEdge := by
      rw [← SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv targetV), Equiv.symm_apply_apply,
        ← Category.assoc]
      change (targetV ≫ pullback.fst q (conePoint K)) ≫ pullback.fst p c = _
      rw [pullback.lift_fst, pullback.lift_fst]
    have congrArrow (d e : (Δ[0] : SSet.{u}) ⟶
        simplicialUndercategory (SSet.const (X := Δ[0]) x))
        (hd : d ≫ p = SSet.const y) (he : e ≫ p = SSet.const y) (h : d = e) :
        underArrow d hd = underArrow e he := by
      subst e
      rfl
    exact (congrArg HomotopyCategory.homMk (congrArrow _ _ _ h₁ hleft)).symm.trans
      (he.trans (congrArg HomotopyCategory.homMk
        ((congrArrow _ _ _ (underPointOfEdge_projection targetEdge) hright).trans
          (underArrow_pointOfEdge targetEdge))))
  have ht := underArrow_triangle (l ≫ a) (coneLeg c hc k) hl h₀ h₁
  exact ⟨k, i, ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    ((HomotopyCategory.homMk_comp_homMk ht).trans hg)⟩

end ConeLegFactoring

/-- Factorization of the Yoneda map `C₀↑ ⟶ Ind_κ(C₀)` through `Ind_κ(C₀)^κ`. -/
def indYonedaToCompact (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    (SSet.uliftFunctor.{u + 1, u}).obj C₀ ⟶
      (kappaCompactObjects.{u + 1, v, u} (indObjects C₀ κ : SSet.{u + 1}) κ : SSet.{u + 1}) :=
  Subcomplex.lift (printedIndYoneda C₀ hκ)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      isKappaCompactObject_printedIndYonedaVertex hκ x.down)

@[reassoc (attr := simp)]
theorem indYonedaToCompact_ι (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) :
    indYonedaToCompact C₀ hκ ≫
        (kappaCompactObjects.{u + 1, v, u} (indObjects C₀ κ : SSet.{u + 1}) κ).ι =
      printedIndYoneda C₀ hκ :=
  Subcomplex.lift_ι _ _

private theorem isColimitDiagram_of_fullSubcategory_ι {K C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory)
    (q : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{u}))
    (hq : IsColimitDiagram (q ≫ (fullSubcategory C P).ι)) : IsColimitDiagram q := by
  let i := (fullSubcategory C P).ι
  let p := simplicialJoinInl K Δ[0] ≫ q
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let d := (simplicialUndercategoryPostcomp p i).app (op ⦋0⦌) c
  have hc : (simplicialUndercategoryVertexEquiv p c).val = q := by
    rw [Equiv.apply_symm_apply]
  have hd : (simplicialUndercategoryVertexEquiv (p ≫ i) d).val = q ≫ i := by
    have hy : SSet.yonedaEquiv.symm d =
        SSet.yonedaEquiv.symm c ≫ simplicialUndercategoryPostcomp p i := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialUndercategoryVertexEquiv_apply_val, hy, simplicialUndercategoryHomEquiv_postcomp,
      ← simplicialUndercategoryVertexEquiv_apply_val, hc]
  rw [← hc]
  apply (isInfinityColimit_iff_isColimitDiagram p c).1
  apply isInfinityColimit_of_fullSubcategory P p c
  change IsInfinityColimit (p ≫ i) d
  rw [isInfinityColimit_iff_isColimitDiagram (p ≫ i) d, hd]
  exact hq

private theorem factor_cone_into_fullSubcategory {K C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory)
    (p : K ⟶ (fullSubcategory C P : SSet.{u}))
    (c : simplicialRightCone K ⟶ C)
    (hp : simplicialRightConeDiagram.app K ≫ c = p ≫ (fullSubcategory C P).ι)
    (hapex : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) ∈
      (fullSubcategory C P).obj (op ⦋0⦌)) :
    ∃ c' : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ c' = p ∧ c' ≫ (fullSubcategory C P).ι = c := by
  have hrange : SSet.Subcomplex.range c ≤ fullSubcategory C P := by
    apply simplicialJoin_range_le_fullSubcategory P (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    · change SSet.Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤ fullSubcategory C P
      rw [hp]
      rintro d _ ⟨x, rfl⟩
      exact (p.app d x).property
    · rintro d _ ⟨x, rfl⟩
      have hconst : SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) =
          simplicialRightConePoint.app K ≫ c := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      change (simplicialRightConePoint.app K ≫ c).app d x ∈ (fullSubcategory C P).obj d
      rw [← hconst]
      exact (fullSubcategory C P).map (SimplexCategory.const d.unop ⦋0⦌ 0).op hapex
  let c' := SSet.Subcomplex.lift c hrange
  have hc' : c' ≫ (fullSubcategory C P).ι = c := SSet.Subcomplex.lift_ι c hrange
  refine ⟨c', (cancel_mono (fullSubcategory C P).ι).1 ?_, hc'⟩
  rw [Category.assoc, hc', hp]

/-- **HTT Lemma 5.4.2.4**: for every small quasicategory `C₀` and regular cardinal `κ`, the
factored Yoneda map `indYonedaToCompact C₀ hκ : C₀↑ ⟶ Ind_κ(C₀)^κ` satisfies
`IsIdempotentCompletion`. -/
theorem isIdempotentCompletion_indYonedaToCompact (C₀ : SSet.{u}) [C₀.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsIdempotentCompletion (indYonedaToCompact C₀ hκ) := by
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  let I := (indObjects C₀ κ : SSet.{u + 1})
  let P : ObjectProperty I.HomotopyCategory :=
    fun X ↦ IsKappaCompactObject.{u + 1, v, u} κ (HomotopyCategory.objEquiv X)
  let : P.IsStableUnderRetracts := ⟨fun r hy ↦ IsKappaCompactObject.of_retract r hy⟩
  refine ⟨?_, ?_, ?_⟩
  · have hcomp : SimplicialMap.IsFullyFaithful (indYonedaToCompact C₀ hκ ≫
        (kappaCompactObjects.{u + 1, v, u} I κ).ι) := by
      rw [indYonedaToCompact_ι]
      exact printedIndYoneda_isFullyFaithful C₀ hκ
    exact isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcategory_ι P) hcomp
  · exact (hasSmallKappaFilteredColimits_isIdempotentComplete
      (hasSmallKappaFilteredColimits_indObjects C₀ hκ)).fullSubcategory P
  · intro y
    let X : I _⦋0⦌ := y.val
    let K := printedYonedaDensityIndex C₀ X.val
    let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C₀ X.val
    have hK : IsKappaFiltered K κ :=
      (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension X.val).2
        ((mem_indObjects_obj_zero C₀ κ X.val).1 X.property)
    have hDiag : simplicialRightConeDiagram.app K ≫ printedYonedaDensityCone C₀ X.val =
        (PointwiseKanExtension.linkProjection (printedYonedaEmbedding C₀) (SSet.const X.val) ≫
          printedIndYoneda C₀ hκ) ≫ (indObjects C₀ κ).ι := by
      rw [Category.assoc, printedIndYoneda_ι]
      exact printedYonedaDensityCone_diagram C₀ X.val
    have hApexMem : SSet.yonedaEquiv
        (simplicialRightConePoint.app K ≫ printedYonedaDensityCone C₀ X.val) ∈
        (indObjects C₀ κ).obj (op ⦋0⦌) := by
      rw [printedYonedaDensityCone_apex C₀ X.val, SSet.yonedaEquiv_const]
      exact X.property
    obtain ⟨c, hcBase, hcι⟩ := factor_cone_into_fullSubcategory _ _ _ hDiag hApexMem
    have hcColim : IsColimitDiagram c :=
      isColimitDiagram_of_fullSubcategory_ι _ c
        (hcι.symm ▸ isColimitDiagram_printedYonedaDensityCone C₀ X.val)
    have hcApex : conePoint K ≫ c = SSet.const X := by
      apply (cancel_mono (indObjects C₀ κ).ι).1
      rw [Category.assoc, hcι, printedYonedaDensityCone_apex C₀ X.val, SSet.const_comp]
      rfl
    have hGeom : simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd (underProj X) c) (coneBase K)) :=
      ((isKappaCompactObject_iff_geometric X).1
        ((mem_kappaCompactObjects_obj_zero X).1 y.property)).2 hK c hcColim
    obtain ⟨k, i, ⟨t⟩⟩ := factor_along_cone_leg c hcApex (Edge.id X) hGeom
    let x₀ : C₀ _⦋0⦌ :=
      ((PointwiseKanExtension.linkProjection (printedYonedaEmbedding C₀)
        (SSet.const X.val)).app (op ⦋0⦌) k).down
    have hBaseK : (coneBase K ≫ c).app (op ⦋0⦌) k =
        (kappaCompactObjects.{u + 1, v, u} I κ).ι.app (op ⦋0⦌)
          ((indYonedaToCompact C₀ hκ).app (op ⦋0⦌) (ULift.up x₀)) := by
      rw [hcBase]
      change (printedIndYoneda C₀ hκ).app (op ⦋0⦌) (ULift.up x₀) = _
      exact congrArg (fun f ↦ f.app (op ⦋0⦌) (ULift.up x₀)) (indYonedaToCompact_ι C₀ hκ).symm
    let rI : Retract (HomotopyCategory.mk X)
        (HomotopyCategory.mk ((kappaCompactObjects.{u + 1, v, u} I κ).ι.app (op ⦋0⦌)
          ((indYonedaToCompact C₀ hκ).app (op ⦋0⦌) (ULift.up x₀)))) :=
      { i := HomotopyCategory.homMk (i.ofEq rfl hBaseK)
        r := HomotopyCategory.homMk ((coneLeg c hcApex k).ofEq hBaseK rfl)
        retract := by
          have ht := HomotopyCategory.homMk_comp_homMk (t.ofEq (by rfl) (by rfl) rfl :
            Edge.CompStruct (i.ofEq rfl hBaseK) ((coneLeg c hcApex k).ofEq hBaseK rfl) (Edge.id X))
          simpa only [HomotopyCategory.homMk_id] using ht }
    let y' : (fullSubcategory I P : SSet.{u + 1}) _⦋0⦌ := y
    let jx' : (fullSubcategory I P : SSet.{u + 1}) _⦋0⦌ :=
      (indYonedaToCompact C₀ hκ).app (op ⦋0⦌) (ULift.up x₀)
    have hFull := (isFullyFaithful_fullSubcategory_ι P).ordinary.some
    refine ⟨ULift.up x₀, ⟨{
      i := hFull.preimage (X := HomotopyCategory.mk y') (Y := HomotopyCategory.mk jx') rI.i
      r := hFull.preimage (X := HomotopyCategory.mk jx') (Y := HomotopyCategory.mk y') rI.r
      retract := hFull.map_injective (by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
          hFull.map_preimage, hFull.map_preimage]
        exact rI.retract) }⟩⟩

/-- For every `κ`-accessible quasicategory `C`, its `κ`-compact subcategory is both essentially
`u`-small and idempotent complete. -/
theorem isEssentiallySmall_and_isIdempotentComplete_kappaCompact
    {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hC : HigherToposTheory.IsIndKappaAccessible.{u} C κ) :
    IsEssentiallySmallQuasicategory.{u} (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}) ∧
      IsIdempotentComplete (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}) := by
  obtain ⟨hκ, C₀, hC₀q, e, he⟩ := hC
  let : C₀.Quasicategory := hC₀q
  let : (kappaCompactObjects.{u + 1, u, u} (indObjects C₀ κ : SSet.{u + 1}) κ :
      SSet.{u + 1}).Quasicategory := quasicategory_kappaCompactObjects _ κ
  let : (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}).Quasicategory :=
    quasicategory_kappaCompactObjects C κ
  have hIC := isIdempotentCompletion_indYonedaToCompact C₀ hκ
  have hSmallInd : IsEssentiallySmallQuasicategory.{u}
      (kappaCompactObjects.{u + 1, u, u} (indObjects C₀ κ : SSet.{u + 1}) κ : SSet.{u + 1}) :=
    (hIC.locallySmall_and_essentiallySmall C₀).2
  have heK := categoricalEquivalences_kappaCompactObjectsMap.{u + 1, u, u} he
    (hasSmallKappaFilteredColimits_indObjects C₀ hκ)
  exact ⟨isEssentiallySmallQuasicategory_of_categoricalEquivalences heK hSmallInd,
    isIdempotentComplete_of_categoricalEquivalences heK hIC.isIdempotentComplete⟩

/-! ### Section 3: Restriction equivalence `Fun^{Acc_κ}(C, D) ⟶ Fun(C^κ, D^κ)` -/

private abbrev kappaContinuousFunctorCategory (κ : Cardinal.{u}) (C D : SSet.{u + 1}) :
    ((ihom C).obj D).Subcomplex :=
  fullSubcategory ((ihom C).obj D) fun f ↦
    IsSmallKappaContinuous.{u + 1, u, u}
      ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv f)) κ

private theorem pre_comp_app {A B C D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (pre (f ≫ g)).app D = (pre g).app D ≫ (pre f).app D := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre,
    ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]

private theorem pre_comp_ihom_map {A B C D : SSet.{u}} (f : A ⟶ B) (g : C ⟶ D) :
    (pre f).app C ≫ (ihom A).map g = (ihom B).map g ≫ (pre f).app D := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq,
    ← Category.id_comp ((ihom B).map g), MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_id_eq_ev, Category.assoc]

private theorem uncurry_app_zero {A B C : SSet.{u}} (φ : C ⟶ (ihom A).obj B)
    (a : A _⦋0⦌) (c : C _⦋0⦌) :
    (uncurry φ).app (op ⦋0⦌) (a, c) =
      ((functionSpaceVertexEquiv A B).symm (φ.app (op ⦋0⦌) c)).app (op ⦋0⦌) a := by
  have h1 : SSet.const (X := (Δ[0] : SSet.{u})) (a, c) =
      lift (SSet.const (X := (Δ[0] : SSet.{u})) a) (SSet.const (X := (Δ[0] : SSet.{u})) c) := by
    apply SSet.yonedaEquiv.injective; rfl
  have h2 : lift (SSet.const (X := (Δ[0] : SSet.{u})) a) (SSet.const (X := (Δ[0] : SSet.{u})) c) ≫
      uncurry φ = SSet.const (X := (Δ[0] : SSet.{u})) (φ.app (op ⦋0⦌) c) ≫ evalAtVertex a B := by
    have hcomp := comp_evalAtVertex a (SSet.const (X := (Δ[0] : SSet.{u})) c ≫ φ)
    rw [← SSet.const_comp (X := (Δ[0] : SSet.{u})) c φ, hcomp,
      MonoidalClosed.uncurry_natural_left, ← Category.assoc]
    congr 1
  have h3 := congrArg SSet.yonedaEquiv (h1.symm ▸ h2)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const] at h3
  rw [h3]
  have h4 := evalAtVertex_functionSpaceVertexEquiv
    ((functionSpaceVertexEquiv A B).symm (φ.app (op ⦋0⦌) c)) a
  rw [Equiv.apply_symm_apply] at h4
  exact h4

private theorem pre_app_zero {A B D : SSet.{u}} (i : A ⟶ B) (v : ((ihom B).obj D) _⦋0⦌) :
    (functionSpaceVertexEquiv A D).symm (((pre i).app D).app (op ⦋0⦌) v) =
      i ≫ (functionSpaceVertexEquiv B D).symm v := by
  apply (functionSpaceVertexEquiv A D).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]
  have h := uncurry_functionSpaceDiagramPoint ((functionSpaceVertexEquiv B D).symm v) (Δ[0] : SSet.{u})
  have h' := uncurry_functionSpaceDiagramPoint (i ≫ (functionSpaceVertexEquiv B D).symm v) (Δ[0] : SSet.{u})
  have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [hδ, Category.id_comp] at h h'
  have hv : SSet.yonedaEquiv.symm v =
      functionSpaceDiagramPoint ((functionSpaceVertexEquiv B D).symm v) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change v = functionSpaceVertexEquiv B D ((functionSpaceVertexEquiv B D).symm v)
    rw [Equiv.apply_symm_apply]
  have hv' : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A D (i ≫ (functionSpaceVertexEquiv B D).symm v)) =
      functionSpaceDiagramPoint (i ≫ (functionSpaceVertexEquiv B D).symm v) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
  rw [hv, hv', h, h', ← Category.assoc]
  have hfst : (i ▷ (Δ[0] : SSet.{u})) ≫ fst B (Δ[0] : SSet.{u}) = fst A (Δ[0] : SSet.{u}) ≫ i :=
    CartesianMonoidalCategory.whiskerRight_fst i (Δ[0] : SSet.{u})
  rw [hfst, Category.assoc]

private theorem ihom_map_app_zero {A C D : SSet.{u}} (j : C ⟶ D) (v : ((ihom A).obj C) _⦋0⦌) :
    (functionSpaceVertexEquiv A D).symm (((ihom A).map j).app (op ⦋0⦌) v) =
      (functionSpaceVertexEquiv A C).symm v ≫ j := by
  apply (functionSpaceVertexEquiv A D).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right]
  have h := uncurry_functionSpaceDiagramPoint ((functionSpaceVertexEquiv A C).symm v) (Δ[0] : SSet.{u})
  have h' := uncurry_functionSpaceDiagramPoint ((functionSpaceVertexEquiv A C).symm v ≫ j) (Δ[0] : SSet.{u})
  have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [hδ, Category.id_comp] at h h'
  have hv : SSet.yonedaEquiv.symm v =
      functionSpaceDiagramPoint ((functionSpaceVertexEquiv A C).symm v) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change v = functionSpaceVertexEquiv A C ((functionSpaceVertexEquiv A C).symm v)
    rw [Equiv.apply_symm_apply]
  have hv' : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A D ((functionSpaceVertexEquiv A C).symm v ≫ j)) =
      functionSpaceDiagramPoint ((functionSpaceVertexEquiv A C).symm v ≫ j) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
  rw [hv, hv', h, h', Category.assoc]

/-- Restriction morphism `Fun^{Acc_κ}(C, D) ⟶ Fun(C^κ, D^κ)` to `κ`-compact full subcategories. -/
def accKappaRestrict (κ : Cardinal.{u}) (C D : SSet.{u + 1}) :
    (accKappaFunctorCategory κ C D : SSet.{u + 1}) ⟶
      (ihom (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})).obj
        (kappaCompactObjects.{u + 1, u, u} D κ : SSet.{u + 1}) :=
  curry (Subcomplex.lift
    (uncurry ((accKappaFunctorCategory κ C D).ι ≫
      (pre (kappaCompactObjects.{u + 1, u, u} C κ).ι).app D))
    (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
      rcases z with ⟨z1, z2⟩
      change IsKappaCompactObject.{u + 1, u, u} κ
        ((uncurry ((accKappaFunctorCategory κ C D).ι ≫
          (pre (kappaCompactObjects.{u + 1, u, u} C κ).ι).app D)).app (op ⦋0⦌) (z1, z2))
      rw [uncurry_app_zero]
      change IsKappaCompactObject.{u + 1, u, u} κ
        (((functionSpaceVertexEquiv _ D).symm
          (((pre (kappaCompactObjects.{u + 1, u, u} C κ).ι).app D).app (op ⦋0⦌) z2.val)).app
          (op ⦋0⦌) z1)
      rw [pre_app_zero]
      exact ((mem_fullSubcategory_obj_zero _ z2.val).1 z2.property).2 z1.val
        ((mem_kappaCompactObjects_obj_zero z1.val).1 z1.property)))

@[reassoc]
theorem accKappaRestrict_post (κ : Cardinal.{u}) (C D : SSet.{u + 1}) :
    accKappaRestrict κ C D ≫
        (ihom (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})).map
          (kappaCompactObjects.{u + 1, u, u} D κ).ι =
      (accKappaFunctorCategory κ C D).ι ≫
        (pre (kappaCompactObjects.{u + 1, u, u} C κ).ι).app D := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, accKappaRestrict, MonoidalClosed.uncurry_curry,
    Subcomplex.lift_ι]

theorem categoricalEquivalences_fullSubcategory_of_iff
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) (Q : ObjectProperty Y.HomotopyCategory)
    (Φ : X ⟶ Y) (hΦ : categoricalEquivalences Φ)
    (hPQ : ∀ x : X _⦋0⦌, P (HomotopyCategory.mk x) ↔ Q (HomotopyCategory.mk (Φ.app (op ⦋0⦌) x)))
    (hQiso : ∀ {y₁ y₂ : Y _⦋0⦌}, Nonempty (HomotopyCategory.mk y₁ ≅ HomotopyCategory.mk y₂) →
      (Q (HomotopyCategory.mk y₁) ↔ Q (HomotopyCategory.mk y₂))) :
    categoricalEquivalences (Subcomplex.lift ((fullSubcategory X P).ι ≫ Φ)
      (range_le_fullSubcategory_of_vertices Q _ fun x ↦
        (hPQ x.val).1 ((mem_fullSubcategory_obj_zero P x.val).1 x.property))) := by
  let ψ := Subcomplex.lift ((fullSubcategory X P).ι ≫ Φ)
    (range_le_fullSubcategory_of_vertices Q _ fun x ↦
      (hPQ x.val).1 ((mem_fullSubcategory_obj_zero P x.val).1 x.property))
  have hψι : ψ ≫ (fullSubcategory Y Q).ι = (fullSubcategory X P).ι ≫ Φ := Subcomplex.lift_ι _ _
  have hff : SimplicialMap.IsFullyFaithful ψ := by
    have hComp : SimplicialMap.IsFullyFaithful ((fullSubcategory X P).ι ≫ Φ) :=
      isFullyFaithful_comp (isFullyFaithful_fullSubcategory_ι P)
        (isFullyFaithful_of_categoricalEquivalences hΦ)
    rw [← hψι] at hComp
    exact isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcategory_ι Q) hComp
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse ψ).2
  refine ⟨⟨fun y ↦ ?_⟩,
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap ψ).1 hff⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  have hess := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse Φ).1 hΦ).1
  obtain ⟨x₀, ⟨iso⟩⟩ := hess.mem_essImage (HomotopyCategory.mk y.val)
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x₀
  have hx : P (HomotopyCategory.mk x) :=
    (hPQ x).2 ((hQiso ⟨iso⟩).2 ((mem_fullSubcategory_obj_zero Q y.val).1 y.property))
  let x' : (fullSubcategory X P : SSet.{u}) _⦋0⦌ :=
    ⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩
  have hFull := (isFullyFaithful_fullSubcategory_ι Q).ordinary.some
  refine ⟨HomotopyCategory.mk x', ⟨hFull.preimageIso iso⟩⟩

private def localTerminalSectionSpaceIso {B D : SSet.{u}} (G : B ⟶ ⊤_ SSet.{u}) :
    sectionSpace (terminal.from D) G ≅ (ihom B).obj D where
  hom := pullback.fst ((ihom B).map (terminal.from D)) (functionSpaceDiagramPoint G)
  inv := pullback.lift (𝟙 ((ihom B).obj D))
    (terminal.from ((ihom B).obj D) ≫ (SSet.stdSimplex.isTerminalObj₀.from (⊤_ SSet.{u})))
    (by
      apply MonoidalClosed.uncurry_injective
      exact terminal.hom_ext _ _)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := pullback.lift_fst _ _ _

private theorem categoricalEquivalences_indContinuousRestrict
    (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} (hD : HasSmallKappaFilteredColimits.{u + 1, u, u} D κ) :
    categoricalEquivalences
      ((kappaContinuousFunctorCategory κ (indObjects C₀ κ : SSet.{u + 1}) D).ι ≫
        (pre (printedIndYoneda C₀ hκ)).app D) := by
  let : D.Quasicategory := hD.quasicategory
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  let I := (indObjects C₀ κ : SSet.{u + 1})
  let P := indYonedaEssentialImageVertices C₀ κ hκ
  let i := (fullSubcategory I P).ι
  let p := terminal.from D
  let G := terminal.from I
  have hp : categoricalFibrations p :=
    (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩
  have hExt : PointwiseKanExtension.HasPointwiseExtensions P p G :=
    hasPointwiseExtensions_indYonedaEssentialImage C₀ hκ hD
  let e := localTerminalSectionSpaceIso (D := D) G
  let e₀ := localTerminalSectionSpaceIso (D := D) (i ≫ G)
  have hvEq (v : ((ihom I).obj D) _⦋0⦌) :
      (PointwiseKanExtension.strictSectionVertexEquiv p G (e.inv.app (op ⦋0⦌) v)).val =
        (functionSpaceVertexEquiv I D).symm v := by
    apply (functionSpaceVertexEquiv I D).injective
    rw [Equiv.apply_symm_apply]
    have hproj := PointwiseKanExtension.strictSectionVertex_projection p G (e.inv.app (op ⦋0⦌) v)
    exact hproj.trans (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) v)
  have hSubEq : (PointwiseKanExtension.pointwiseExtensions P p G).preimage e.inv =
      kappaContinuousFunctorCategory κ I D := by
    ext d s
    simp only [Subcomplex.preimage_obj, Set.mem_preimage, mem_fullSubcategory_obj]
    constructor <;> intro h a
    · have h1 := (PointwiseKanExtension.mem_pointwiseExtensions_vertex P p G _).1
        ((mem_fullSubcategory_obj_zero _ _).2 (h a))
      have hpw : FullInclusionKanExtension.IsPointwiseLeftKan P
          ((functionSpaceVertexEquiv I D).symm (((ihom I).obj D).map a.op s)) := by
        intro v
        have hrel := h1.pointwise v
        rw [← NatTrans.naturality_apply e.inv a.op s, hvEq] at hrel
        rwa [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
          ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff] at hrel
      exact (isPointwiseLeftKan_indYonedaEssentialImage_iff_isSmallKappaContinuous C₀ hκ _).1 hpw
    · have hcont : IsSmallKappaContinuous.{u + 1, u, u}
          ((functionSpaceVertexEquiv I D).symm (((ihom I).obj D).map a.op s)) κ := h a
      have hpw := (isPointwiseLeftKan_indYonedaEssentialImage_iff_isSmallKappaContinuous C₀ hκ _).2
        hcont
      apply (mem_fullSubcategory_obj_zero _ _).1
      apply (PointwiseKanExtension.mem_pointwiseExtensions_vertex P p G _).2
      rw [← NatTrans.naturality_apply e.inv a.op s]
      refine ⟨rfl, terminal.hom_ext _ _, fun v ↦ ?_⟩
      rw [hvEq, PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
        ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
      exact hpw v
  let aIso : (PointwiseKanExtension.pointwiseExtensions P p G : SSet.{u + 1}) ≅
      (kappaContinuousFunctorCategory κ I D : SSet.{u + 1}) :=
    { hom := Subcomplex.lift ((PointwiseKanExtension.pointwiseExtensions P p G).ι ≫ e.hom) (by
        rintro d _ ⟨x, rfl⟩
        rw [← hSubEq]
        change e.inv.app d (e.hom.app d x.val) ∈
          (PointwiseKanExtension.pointwiseExtensions P p G).obj d
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id d) x.val
        exact h.symm ▸ x.property)
      inv := Subcomplex.lift ((kappaContinuousFunctorCategory κ I D).ι ≫ e.inv) (by
        rintro d _ ⟨x, rfl⟩
        have hx : x.val ∈ ((PointwiseKanExtension.pointwiseExtensions P p G).preimage e.inv).obj d :=
          hSubEq.symm ▸ x.property
        exact hx)
      hom_inv_id := (cancel_mono (PointwiseKanExtension.pointwiseExtensions P p G).ι).1 (by
        simp [Category.assoc])
      inv_hom_id := (cancel_mono (kappaContinuousFunctorCategory κ I D).ι).1 (by
        simp [Category.assoc]) }
  let bIso : (PointwiseKanExtension.commaColimitDiagrams P p G : SSet.{u + 1}) ≅
      sectionSpace p (i ≫ G) :=
    { hom := (PointwiseKanExtension.commaColimitDiagrams P p G).ι
      inv := Subcomplex.lift (𝟙 _)
        (by rw [PointwiseKanExtension.commaColimitDiagrams_eq_top P p G hExt]; exact le_top)
      inv_hom_id := Subcomplex.lift_ι _ _
      hom_inv_id := (cancel_mono (PointwiseKanExtension.commaColimitDiagrams P p G).ι).1 (by
        rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id, Category.id_comp]) }
  have hTriv : trivialKanFibrations ((kappaContinuousFunctorCategory κ I D).ι ≫ (pre i).app D) := by
    apply (trivialKanFibrations.arrow_mk_iso_iff
      (Arrow.isoMk aIso (bIso ≪≫ e₀) ?_)).1
      (PointwiseKanExtension.trivialKanFibrations_pointwiseRestriction P p G hp)
    symm
    change PointwiseKanExtension.pointwiseRestriction P p G ≫ bIso.hom ≫ e₀.hom =
      aIso.hom ≫ (kappaContinuousFunctorCategory κ I D).ι ≫ (pre i).app D
    have hb : bIso.hom = (PointwiseKanExtension.commaColimitDiagrams P p G).ι := rfl
    rw [← Category.assoc, hb, PointwiseKanExtension.pointwiseRestriction_ι, Category.assoc]
    have hA : aIso.hom ≫ (kappaContinuousFunctorCategory κ I D).ι =
        (PointwiseKanExtension.pointwiseExtensions P p G).ι ≫ e.hom := by
      dsimp only [aIso]; exact Subcomplex.lift_ι _ _
    rw [← Category.assoc aIso.hom, hA, Category.assoc]
    congr 1
    dsimp only [e, e₀, localTerminalSectionSpaceIso, sectionSpaceRestriction]
    exact pullback.lift_fst _ _ _
  have hCat1 : categoricalEquivalences ((kappaContinuousFunctorCategory κ I D).ι ≫ (pre i).app D) :=
    categoricalEquivalence_of_rlp_monomorphisms
      (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms])
  have hEqJ : toIndYonedaEssentialImage C₀ κ hκ ≫ i = printedIndYoneda C₀ hκ := by
    rw [toIndYonedaEssentialImage_ι]
    apply (cancel_mono (indObjects C₀ κ).ι).1
    rw [indYonedaEmbedding_ι, printedIndYoneda_ι]
  have hPreTo : categoricalEquivalences ((pre (toIndYonedaEssentialImage C₀ κ hκ)).app D) :=
    (SSet.categoricalEquivalences_iff_pre _).1
      (categoricalEquivalences_toIndYonedaEssentialImage C₀ κ hκ) D
  have hComp : (kappaContinuousFunctorCategory κ I D).ι ≫ (pre (printedIndYoneda C₀ hκ)).app D =
      ((kappaContinuousFunctorCategory κ I D).ι ≫ (pre i).app D) ≫
        (pre (toIndYonedaEssentialImage C₀ κ hκ)).app D := by
    rw [Category.assoc, ← hEqJ, pre_comp_app]
  rw [hComp]
  exact categoricalEquivalences.comp_mem _ _ hCat1 hPreTo

private theorem categoricalEquivalences_accKappaRestrict_ind
    (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} (hD : HasSmallKappaFilteredColimits.{u + 1, u, u} D κ) :
    categoricalEquivalences (accKappaRestrict κ (indObjects C₀ κ : SSet.{u + 1}) D) := by
  let : D.Quasicategory := hD.quasicategory
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  let I := (indObjects C₀ κ : SSet.{u + 1})
  let IK := (kappaCompactObjects.{u + 1, u, u} I κ : SSet.{u + 1})
  let DK := (kappaCompactObjects.{u + 1, u, u} D κ : SSet.{u + 1})
  let : IK.Quasicategory := quasicategory_kappaCompactObjects I κ
  let : DK.Quasicategory := quasicategory_kappaCompactObjects D κ
  have hIC := isIdempotentCompletion_indYonedaToCompact C₀ hκ
  have hDKIdem : IsIdempotentComplete DK := by
    let PD : ObjectProperty D.HomotopyCategory :=
      fun X ↦ IsKappaCompactObject.{u + 1, u, u} κ (HomotopyCategory.objEquiv X)
    let : PD.IsStableUnderRetracts := ⟨fun r hy ↦ IsKappaCompactObject.of_retract r hy⟩
    exact (hasSmallKappaFilteredColimits_isIdempotentComplete hD).fullSubcategory PD
  have hRight : categoricalEquivalences ((pre (indYonedaToCompact C₀ hκ)).app DK) :=
    (isCategoricalEquivalence_pre_idempotentCompletion (indYonedaToCompact C₀ hκ)
      hIC.isFullyFaithful hIC.isIdempotentComplete hDKIdem hIC.retractDense).categoricalEquivalences
  let Q : ObjectProperty ((ihom U).obj D).HomotopyCategory :=
    fun g ↦ ∀ x : U _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ
      (((functionSpaceVertexEquiv U D).symm (HomotopyCategory.objEquiv g)).app (op ⦋0⦌) x)
  let postIso : ((ihom U).obj DK) ≅ (fullSubcategory ((ihom U).obj D) Q : SSet.{u + 1}) :=
    { hom := Subcomplex.lift ((ihom U).map (kappaCompactObjects.{u + 1, u, u} D κ).ι) (by
        rintro d _ ⟨σ, rfl⟩
        rw [mem_fullSubcategory_obj]
        intro a x
        change IsKappaCompactObject.{u + 1, u, u} κ
          (((functionSpaceVertexEquiv U D).symm
            (((ihom U).obj D).map a.op
              (((ihom U).map (kappaCompactObjects.{u + 1, u, u} D κ).ι).app d σ))).app (op ⦋0⦌) x)
        have hPostV : (functionSpaceVertexEquiv U D).symm
            (((ihom U).obj D).map a.op
              (((ihom U).map (kappaCompactObjects.{u + 1, u, u} D κ).ι).app d σ)) =
            (functionSpaceVertexEquiv U DK).symm (((ihom U).obj DK).map a.op σ) ≫
              (kappaCompactObjects.{u + 1, u, u} D κ).ι := by
          rw [← NatTrans.naturality_apply ((ihom U).map (kappaCompactObjects.{u + 1, u, u} D κ).ι)]
          exact ihom_map_app_zero (kappaCompactObjects.{u + 1, u, u} D κ).ι _
        rw [hPostV]
        exact (mem_kappaCompactObjects_obj_zero _).1
          (((functionSpaceVertexEquiv U DK).symm (((ihom U).obj DK).map a.op σ)).app (op ⦋0⦌) x).property)
      inv := curry (Subcomplex.lift (uncurry (fullSubcategory ((ihom U).obj D) Q).ι)
        (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
          rcases z with ⟨z1, z2⟩
          change IsKappaCompactObject.{u + 1, u, u} κ
            ((uncurry (fullSubcategory ((ihom U).obj D) Q).ι).app (op ⦋0⦌) (z1, z2))
          rw [uncurry_app_zero]
          exact ((mem_fullSubcategory_obj_zero Q z2.val).1 z2.property) z1))
      hom_inv_id := by
        apply MonoidalClosed.uncurry_injective
        apply (cancel_mono (kappaCompactObjects.{u + 1, u, u} D κ).ι).1
        have hHom : Subcomplex.lift ((ihom U).map (kappaCompactObjects.{u + 1, u, u} D κ).ι)
            (by
              rintro d _ ⟨σ, rfl⟩
              rw [mem_fullSubcategory_obj]
              intro a x
              change IsKappaCompactObject.{u + 1, u, u} κ
                (((functionSpaceVertexEquiv U D).symm
                  (((ihom U).obj D).map a.op
                    (((ihom U).map (kappaCompactObjects.{u + 1, u, u} D κ).ι).app d σ))).app (op ⦋0⦌) x)
              have hPostV : (functionSpaceVertexEquiv U D).symm
                  (((ihom U).obj D).map a.op
                    (((ihom U).map (kappaCompactObjects.{u + 1, u, u} D κ).ι).app d σ)) =
                  (functionSpaceVertexEquiv U DK).symm (((ihom U).obj DK).map a.op σ) ≫
                    (kappaCompactObjects.{u + 1, u, u} D κ).ι := by
                rw [← NatTrans.naturality_apply ((ihom U).map (kappaCompactObjects.{u + 1, u, u} D κ).ι)]
                exact ihom_map_app_zero (kappaCompactObjects.{u + 1, u, u} D κ).ι _
              rw [hPostV]
              exact (mem_kappaCompactObjects_obj_zero _).1
                (((functionSpaceVertexEquiv U DK).symm (((ihom U).obj DK).map a.op σ)).app (op ⦋0⦌) x).property) ≫
            (fullSubcategory ((ihom U).obj D) Q).ι =
            (ihom U).map (kappaCompactObjects.{u + 1, u, u} D κ).ι := Subcomplex.lift_ι _ _
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc,
          Subcomplex.lift_ι, ← MonoidalClosed.uncurry_natural_left, hHom,
          ← Category.id_comp ((ihom U).map (kappaCompactObjects.{u + 1, u, u} D κ).ι),
          MonoidalClosed.uncurry_natural_right]
      inv_hom_id := by
        apply (cancel_mono (fullSubcategory ((ihom U).obj D) Q).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Subcomplex.lift_ι] }
  let PSub : ObjectProperty (kappaContinuousFunctorCategory κ I D : SSet.{u + 1}).HomotopyCategory :=
    fun v ↦ PreservesKappaCompactObjects.{u + 1, u, u} κ
      ((functionSpaceVertexEquiv I D).symm (HomotopyCategory.objEquiv v).val)
  let Φ : (kappaContinuousFunctorCategory κ I D : SSet.{u + 1}) ⟶ (ihom U).obj D :=
    (kappaContinuousFunctorCategory κ I D).ι ≫ (pre (printedIndYoneda C₀ hκ)).app D
  have hΦ : categoricalEquivalences Φ := categoricalEquivalences_indContinuousRestrict C₀ hκ hD
  have hPQ : ∀ v : (kappaContinuousFunctorCategory κ I D : SSet.{u + 1}) _⦋0⦌,
      PSub (HomotopyCategory.mk v) ↔ Q (HomotopyCategory.mk (Φ.app (op ⦋0⦌) v)) := by
    intro v
    have hΦv : (functionSpaceVertexEquiv U D).symm (Φ.app (op ⦋0⦌) v) =
        printedIndYoneda C₀ hκ ≫ (functionSpaceVertexEquiv I D).symm v.val :=
      pre_app_zero (printedIndYoneda C₀ hκ) v.val
    constructor
    · intro hPres x
      change IsKappaCompactObject.{u + 1, u, u} κ
        (((functionSpaceVertexEquiv U D).symm (Φ.app (op ⦋0⦌) v)).app (op ⦋0⦌) x)
      rw [hΦv]
      exact hPres _ (isKappaCompactObject_printedIndYonedaVertex hκ x.down)
    · intro hQ x hx
      let xK : IK _⦋0⦌ := ⟨x, (mem_kappaCompactObjects_obj_zero x).2 hx⟩
      obtain ⟨c, ⟨rK⟩⟩ := hIC.retractDense xK
      have hObj1 : (SSet.mapHomotopyCategory (kappaCompactObjects.{u + 1, u, u} I κ).ι).obj
          (HomotopyCategory.mk xK) = HomotopyCategory.mk x := rfl
      have hObj2 : (SSet.mapHomotopyCategory (kappaCompactObjects.{u + 1, u, u} I κ).ι).obj
          (HomotopyCategory.mk ((indYonedaToCompact C₀ hκ).app (op ⦋0⦌) c)) =
          HomotopyCategory.mk ((printedIndYoneda C₀ hκ).app (op ⦋0⦌) c) :=
        congrArg HomotopyCategory.mk (congrArg (fun k ↦ k.app (op ⦋0⦌) c)
          (indYonedaToCompact_ι C₀ hκ))
      let rI : Retract (HomotopyCategory.mk x)
          (HomotopyCategory.mk ((printedIndYoneda C₀ hκ).app (op ⦋0⦌) c)) :=
        { i := (eqToIso hObj1).inv ≫
            (SSet.mapHomotopyCategory (kappaCompactObjects.{u + 1, u, u} I κ).ι).map rK.i ≫
            (eqToIso hObj2).hom
          r := (eqToIso hObj2).inv ≫
            (SSet.mapHomotopyCategory (kappaCompactObjects.{u + 1, u, u} I κ).ι).map rK.r ≫
            (eqToIso hObj1).hom
          retract := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
            rw [← Category.assoc ((SSet.mapHomotopyCategory _).map rK.i),
              ← CategoryTheory.Functor.map_comp, rK.retract, CategoryTheory.Functor.map_id,
              Category.id_comp, Iso.inv_hom_id] }
      let F := (functionSpaceVertexEquiv I D).symm v.val
      let rD : Retract (HomotopyCategory.mk (F.app (op ⦋0⦌) x))
          (HomotopyCategory.mk ((printedIndYoneda C₀ hκ ≫ F).app (op ⦋0⦌) c)) :=
        { i := (SSet.mapHomotopyCategory F).map rI.i
          r := (SSet.mapHomotopyCategory F).map rI.r
          retract := by
            rw [← CategoryTheory.Functor.map_comp, rI.retract, CategoryTheory.Functor.map_id]; rfl }
      have hFc : IsKappaCompactObject.{u + 1, u, u} κ
          ((printedIndYoneda C₀ hκ ≫ F).app (op ⦋0⦌) c) := by
        rw [← hΦv]
        exact hQ c
      exact IsKappaCompactObject.of_retract rD hFc
  have hQiso : ∀ {y₁ y₂ : ((ihom U).obj D) _⦋0⦌},
      Nonempty (HomotopyCategory.mk y₁ ≅ HomotopyCategory.mk y₂) →
      (Q (HomotopyCategory.mk y₁) ↔ Q (HomotopyCategory.mk y₂)) := by
    intro y₁ y₂ hIso
    have hH : AreHomotopic ((functionSpaceVertexEquiv U D).symm y₁)
        ((functionSpaceVertexEquiv U D).symm y₂) := by
      have heq : ∀ y : ((ihom U).obj D) _⦋0⦌,
          (functorSimplicialSetVertexEquiv U D).symm ((functionSpaceVertexEquiv U D).symm y) = y :=
        fun y ↦ Equiv.apply_symm_apply (functionSpaceVertexEquiv U D) y
      unfold AreHomotopic
      rwa [heq y₁, heq y₂]
    constructor <;> intro h x
    · obtain ⟨iso⟩ := areHomotopic_vertexIso hH x
      exact isKappaCompactObject_of_iso iso.symm (h x)
    · obtain ⟨iso⟩ := areHomotopic_vertexIso hH x
      exact isKappaCompactObject_of_iso iso (h x)
  have hSubCat : categoricalEquivalences
      (Subcomplex.lift ((fullSubcategory (kappaContinuousFunctorCategory κ I D : SSet.{u + 1}) PSub).ι ≫ Φ)
        (range_le_fullSubcategory_of_vertices Q _ fun v ↦
          (hPQ v.val).1 ((mem_fullSubcategory_obj_zero PSub v.val).1 v.property))) :=
    categoricalEquivalences_fullSubcategory_of_iff PSub Q Φ hΦ hPQ hQiso
  let accIso : (accKappaFunctorCategory κ I D : SSet.{u + 1}) ≅
      (fullSubcategory (kappaContinuousFunctorCategory κ I D : SSet.{u + 1}) PSub : SSet.{u + 1}) :=
    { hom := Subcomplex.lift
        (Subcomplex.lift (accKappaFunctorCategory κ I D).ι
          (range_le_fullSubcategory_of_vertices _ _ fun v ↦
            ((mem_fullSubcategory_obj_zero _ v.val).1 v.property).1))
        (range_le_fullSubcategory_of_vertices PSub _ fun v ↦
          ((mem_fullSubcategory_obj_zero _ v.val).1 v.property).2)
      inv := Subcomplex.lift
        ((fullSubcategory _ PSub).ι ≫ (kappaContinuousFunctorCategory κ I D).ι)
        (range_le_fullSubcategory_of_vertices _ _ fun v ↦
          ⟨(mem_fullSubcategory_obj_zero _ v.val.val).1 v.val.property,
            (mem_fullSubcategory_obj_zero PSub v.val).1 v.property⟩)
      hom_inv_id := (cancel_mono (accKappaFunctorCategory κ I D).ι).1 (by
        simp [Category.assoc])
      inv_hom_id := (cancel_mono (fullSubcategory _ PSub).ι).1
        ((cancel_mono (kappaContinuousFunctorCategory κ I D).ι).1 (by
          simp [Category.assoc])) }
  have : IsIso postIso.hom := Iso.isIso_hom postIso
  have : IsIso postIso.inv := Iso.isIso_inv postIso
  have : IsIso accIso.hom := Iso.isIso_hom accIso
  have hTri : accKappaRestrict κ I D ≫ (pre (indYonedaToCompact C₀ hκ)).app DK =
      accIso.hom ≫
        Subcomplex.lift ((fullSubcategory _ PSub).ι ≫ Φ)
          (range_le_fullSubcategory_of_vertices Q _ fun v ↦
            (hPQ v.val).1 ((mem_fullSubcategory_obj_zero PSub v.val).1 v.property)) ≫
        postIso.inv := by
    apply (cancel_mono postIso.hom).1
    apply (cancel_mono (fullSubcategory ((ihom U).obj D) Q).ι).1
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Subcomplex.lift_ι]
    have hPostH : postIso.hom ≫ (fullSubcategory ((ihom U).obj D) Q).ι =
        (ihom U).map (kappaCompactObjects.{u + 1, u, u} D κ).ι := by
      dsimp only [postIso]; exact Subcomplex.lift_ι _ _
    rw [hPostH, pre_comp_ihom_map, ← Category.assoc, accKappaRestrict_post, Category.assoc,
      ← pre_comp_app, indYonedaToCompact_ι]
    have hAcc : accIso.hom ≫ (fullSubcategory _ PSub).ι ≫
        (kappaContinuousFunctorCategory κ I D).ι = (accKappaFunctorCategory κ I D).ι := by
      simp [accIso]
    change (accKappaFunctorCategory κ I D).ι ≫ (pre (printedIndYoneda C₀ hκ)).app D =
      accIso.hom ≫ (fullSubcategory _ PSub).ι ≫ (kappaContinuousFunctorCategory κ I D).ι ≫
        (pre (printedIndYoneda C₀ hκ)).app D
    rw [← Category.assoc, ← Category.assoc, Category.assoc accIso.hom, hAcc]
  have hLeft : categoricalEquivalences
      (accKappaRestrict κ I D ≫ (pre (indYonedaToCompact C₀ hκ)).app DK) := by
    rw [hTri]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso accIso.hom)
      (categoricalEquivalences.comp_mem _ _ hSubCat (categoricalEquivalences.of_isIso postIso.inv))
  exact categoricalEquivalences.of_postcomp _ _ hRight hLeft

/-- For any `κ`-accessible quasicategory `C` and any `D` admitting `u`-small `κ`-filtered colimits,
restriction `accKappaRestrict κ C D : Fun^{Acc_κ}(C, D) ⟶ Fun(C^κ, D^κ)` is a categorical
equivalence. -/
theorem categoricalEquivalences_accKappaRestrict
    {C D : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hC : HigherToposTheory.IsIndKappaAccessible.{u} C κ)
    (hD : HasSmallKappaFilteredColimits.{u + 1, u, u} D κ) :
    categoricalEquivalences (accKappaRestrict κ C D) := by
  let : D.Quasicategory := hD.quasicategory
  obtain ⟨hκ, C₀, hC₀q, e, he⟩ := hC
  let : C₀.Quasicategory := hC₀q
  let I := (indObjects C₀ κ : SSet.{u + 1})
  let hI := hasSmallKappaFilteredColimits_indObjects C₀ hκ
  let IK := (kappaCompactObjects.{u + 1, u, u} I κ : SSet.{u + 1})
  let CK := (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})
  let DK := (kappaCompactObjects.{u + 1, u, u} D κ : SSet.{u + 1})
  let : IK.Quasicategory := quasicategory_kappaCompactObjects I κ
  let : CK.Quasicategory := quasicategory_kappaCompactObjects C κ
  let : DK.Quasicategory := quasicategory_kappaCompactObjects D κ
  let hePres : PreservesKappaCompactObjects.{u + 1, u, u} κ e :=
    preservesKappaCompactObjects_of_categoricalEquivalences he hI
  let eK : IK ⟶ CK := kappaCompactObjectsMap.{u + 1, u, u} e hePres
  have heK : categoricalEquivalences eK :=
    categoricalEquivalences_kappaCompactObjectsMap.{u + 1, u, u} he hI
  have hPreE : categoricalEquivalences ((pre e).app D) :=
    (SSet.categoricalEquivalences_iff_pre e).1 he D
  have hPreEK : categoricalEquivalences ((pre eK).app DK) :=
    (SSet.categoricalEquivalences_iff_pre eK).1 heK DK
  have hPQ : ∀ v : ((ihom C).obj D) _⦋0⦌,
      (let F := (functionSpaceVertexEquiv C D).symm v
       IsSmallKappaContinuous.{u + 1, u, u} F κ ∧ PreservesKappaCompactObjects.{u + 1, u, u} κ F) ↔
      (let G := (functionSpaceVertexEquiv I D).symm (((pre e).app D).app (op ⦋0⦌) v)
       IsSmallKappaContinuous.{u + 1, u, u} G κ ∧ PreservesKappaCompactObjects.{u + 1, u, u} κ G) := by
    intro v
    let F := (functionSpaceVertexEquiv C D).symm v
    change (IsSmallKappaContinuous.{u + 1, u, u} F κ ∧ PreservesKappaCompactObjects.{u + 1, u, u} κ F) ↔
      (IsSmallKappaContinuous.{u + 1, u, u}
          ((functionSpaceVertexEquiv I D).symm (((pre e).app D).app (op ⦋0⦌) v)) κ ∧
        PreservesKappaCompactObjects.{u + 1, u, u} κ
          ((functionSpaceVertexEquiv I D).symm (((pre e).app D).app (op ⦋0⦌) v)))
    rw [pre_app_zero]
    obtain ⟨g, hge, heg⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
    have hg : categoricalEquivalences g :=
      (categoricalEquivalences_iff_exists_inverse g).2 ⟨e, heg, hge⟩
    have hCCol := hasSmallKappaFilteredColimits_of_categoricalEquivalences he hI
    constructor
    · rintro ⟨hFcont, hFpres⟩
      exact ⟨AccessibleFunctors.isSmallKappaContinuous_comp
          (AccessibleFunctors.isSmallKappaContinuous_of_categoricalEquivalences hI he) hFcont,
        preservesKappaCompactObjects_comp hePres hFpres⟩
    · rintro ⟨hEFcont, hEFpres⟩
      have hGcont := AccessibleFunctors.isSmallKappaContinuous_of_categoricalEquivalences hCCol hg
      have hGpres := preservesKappaCompactObjects_of_categoricalEquivalences hg hCCol
      have hGEF : AreHomotopic (g ≫ (e ≫ F)) F := by
        rw [← Category.assoc]
        simpa only [Category.id_comp] using
          ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heg).comp_right F
      exact ⟨(isSmallKappaContinuous_iff_of_areHomotopic hGEF).1
          (AccessibleFunctors.isSmallKappaContinuous_comp hGcont hEFcont),
        (preservesKappaCompactObjects_iff_of_areHomotopic hGEF).1
          (preservesKappaCompactObjects_comp hGpres hEFpres)⟩
  have hQiso : ∀ {y₁ y₂ : ((ihom I).obj D) _⦋0⦌},
      Nonempty (HomotopyCategory.mk y₁ ≅ HomotopyCategory.mk y₂) →
      ((let G := (functionSpaceVertexEquiv I D).symm y₁
        IsSmallKappaContinuous.{u + 1, u, u} G κ ∧ PreservesKappaCompactObjects.{u + 1, u, u} κ G) ↔
       (let G := (functionSpaceVertexEquiv I D).symm y₂
        IsSmallKappaContinuous.{u + 1, u, u} G κ ∧ PreservesKappaCompactObjects.{u + 1, u, u} κ G)) := by
    intro y₁ y₂ hIso
    have hH : AreHomotopic ((functionSpaceVertexEquiv I D).symm y₁)
        ((functionSpaceVertexEquiv I D).symm y₂) := by
      have heq : ∀ y : ((ihom I).obj D) _⦋0⦌,
          (functorSimplicialSetVertexEquiv I D).symm ((functionSpaceVertexEquiv I D).symm y) = y :=
        fun y ↦ Equiv.apply_symm_apply (functionSpaceVertexEquiv I D) y
      unfold AreHomotopic
      rwa [heq y₁, heq y₂]
    exact and_congr (isSmallKappaContinuous_iff_of_areHomotopic hH)
      (preservesKappaCompactObjects_iff_of_areHomotopic hH)
  let preAcc : (accKappaFunctorCategory κ C D : SSet.{u + 1}) ⟶
      (accKappaFunctorCategory κ I D : SSet.{u + 1}) :=
    Subcomplex.lift ((accKappaFunctorCategory κ C D).ι ≫ (pre e).app D)
      (range_le_fullSubcategory_of_vertices _ _ fun v ↦
        (hPQ v.val).1 ((mem_fullSubcategory_obj_zero _ v.val).1 v.property))
  have hPreAcc : categoricalEquivalences preAcc :=
    categoricalEquivalences_fullSubcategory_of_iff _ _ ((pre e).app D) hPreE hPQ hQiso
  have hSq : accKappaRestrict κ C D ≫ (pre eK).app DK = preAcc ≫ accKappaRestrict κ I D := by
    have : Mono ((ihom IK).map (kappaCompactObjects.{u + 1, u, u} D κ).ι) :=
      CategoryTheory.Functor.map_mono _ _
    apply (cancel_mono ((ihom IK).map (kappaCompactObjects.{u + 1, u, u} D κ).ι)).1
    have hPreAccι : preAcc ≫ (accKappaFunctorCategory κ I D).ι =
        (accKappaFunctorCategory κ C D).ι ≫ (pre e).app D := Subcomplex.lift_ι _ _
    rw [Category.assoc, pre_comp_ihom_map, ← Category.assoc, accKappaRestrict_post, Category.assoc,
      Category.assoc, accKappaRestrict_post, ← Category.assoc preAcc, hPreAccι,
      Category.assoc, ← pre_comp_app, ← pre_comp_app, kappaCompactObjectsMap_ι]
  have hInd : categoricalEquivalences (accKappaRestrict κ I D) :=
    categoricalEquivalences_accKappaRestrict_ind C₀ hκ hD
  have hComp : categoricalEquivalences (accKappaRestrict κ C D ≫ (pre eK).app DK) := by
    rw [hSq]
    exact categoricalEquivalences.comp_mem _ _ hPreAcc hInd
  exact categoricalEquivalences.of_postcomp _ _ hPreEK hComp

end

end HigherToposTheory.AccessibleLocalization
