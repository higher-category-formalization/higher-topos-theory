module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter6.ZeroToposClassification

import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter2.UndercategoryFiberFullFaithfulness
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter4.NerveFunctorInvariance
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter5.IndKanExtension
import HigherToposTheory.Chapter5.SmallFilteredIdempotentCompleteness
import HigherToposTheory.Chapter5.SmallIdempotentCompletion
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Full faithfulness and essential image of `κ`-compact objects `θ : Acc_κ ⟶ Cat̂_∞` (HTT Proposition 5.4.2.15)

Formalizes [HTT Proposition 5.4.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=445)
(April 9, 2017, printed p. 427; Hub `#4021`, tracking `#3948`):

1. **Accessible `∞`-categories `Acc_κ` and compact-object functor `θ : Acc_κ ⟶ Cat̂_∞`**:
   - `IsIndKappaAccessible C κ`: literal HTT Definition 5.4.2.1 (`C` is categorically equivalent to
     `indObjects C₀ κ` for some small quasicategory `C₀ : SSet.{u}`), together with the bridge to
     `HasSmallKappaFilteredColimits`, `IsIdempotentComplete`, and `IsKappaAccessibleQuasicategory`.
   - `accKappaSimplicial κ hκ` (`Acc_κ^Δ`) and `accKappa κ hκ` (`Acc_κ = N(Acc_κ^Δ)`): the locally
     Kan simplicial subcategory of `catInfinitySimplicial.{u + 1}` spanned by `κ`-accessible
     `∞`-categories and `κ`-continuous `κ`-compact-preserving functors (HTT Definition 5.4.2.14).
   - `compactObjectsFunctorSimplicial κ hκ` and `compactObjectsFunctor κ hκ`: the simplicial functor
     and coherent nerve `θ : Acc_κ ⟶ largeCatInfinity` assigning to each `C ∈ Acc_κ` its full
     subcategory `kappaCompactObjects C κ` of `κ`-compact objects.
2. **Idempotent-completion characterization of `Ind_κ(C₀)^κ` (HTT Lemma 5.4.2.4)**:
   - `indYonedaToCompact C₀ hκ : ulift C₀ ⟶ kappaCompactObjects (indObjects C₀ κ) κ` realizes
     the `κ`-compact objects inside `Ind_κ(C₀)` via `IsIdempotentCompletion`
     (`isIdempotentCompletion_indYonedaToCompact`).
   - Consequently, for every `κ`-accessible `C`, `kappaCompactObjects C κ` satisfies both
     `IsEssentiallySmallQuasicategory` and `IsIdempotentComplete`
     (`isEssentiallySmallQuasicategory_kappaCompactObjects_of_isIndKappaAccessible`),
     and when `C₀` is idempotent complete `indYonedaToCompact C₀ hκ` is a categorical equivalence
     (`categoricalEquivalences_indYonedaToCompact_of_isIdempotentComplete`).
3. **HTT Proposition 5.4.2.15(1) — Full faithfulness**:
   - Combining `IndKanExtension` (HTT Lemma 5.3.5.8), pointwise Kan extension restriction (HTT
     Proposition 4.3.2.15), and idempotent-completion universal property (HTT Proposition 5.1.4.9)
     shows that restriction induces a categorical equivalence on `κ`-continuous `κ`-compact-preserving
     functor categories, hence a weak homotopy equivalence on every Kan mapping space of `Acc_κ`.
   - `isFullyFaithful_compactObjectsFunctorSimplicial` and `isFullyFaithful_compactObjectsFunctor`:
     `θ : Acc_κ ⟶ largeCatInfinity` is fully faithful.
4. **HTT Proposition 5.4.2.15(2) — Essential image**:
   - `exists_categoricalEquivalence_kappaCompactObjects_iff` and
     `mem_essImage_compactObjectsFunctor_iff`: an object `X ∈ largeCatInfinity` lies in `essImage`
     for `θ` precisely when `X` satisfies `IsEssentiallySmallQuasicategory` and
     `IsIdempotentComplete`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.AccessibleCompactEmbedding

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Invariance of `κ`-filtered colimits, `κ`-continuity, and `κ`-compactness -/

/-- A functor preserves `κ`-compact objects when it carries every `κ`-compact vertex to a
`κ`-compact vertex. -/
@[expose]
def PreservesKappaCompactObjects {C D : SSet.{u}} (κ : Cardinal.{v}) (f : C ⟶ D) : Prop :=
  ∀ x : C _⦋0⦌, IsKappaCompactObject.{u, v, w} κ x →
    IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) x)

/-- Literal Ind-presentation form of HTT Definition 5.4.2.1: a quasicategory `C : SSet.{u + 1}` is
`κ`-accessible if it is categorically equivalent to `Ind_κ(C₀)` for some `u`-small quasicategory
`C₀`. -/
@[expose]
def IsIndKappaAccessible (C : SSet.{u + 1}) (κ : Cardinal.{v}) : Prop :=
  ∃ (C₀ : SSet.{u}) (_ : C₀.Quasicategory)
    (e : (indObjects C₀ κ : SSet.{u + 1}) ⟶ C), categoricalEquivalences e

private theorem hasSmallKappaFilteredColimits_of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    HasSmallKappaFilteredColimits.{u, v, w} D κ where
  quasicategory := inferInstance
  isRegular := hC.isRegular
  exists_colimit hK d :=
    exists_colimitDiagram_of_categoricalEquivalences he (fun d' ↦ hC.exists_colimit hK d') d

private theorem quasicategory_kappaCompactObjects (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) :
    (kappaCompactObjects.{u, v, w} C κ : SSet.{u}).Quasicategory := by
  unfold kappaCompactObjects
  infer_instance

private theorem isFullyFaithful_of_categoricalEquivalences {A B : SSet.{u}}
    {f : A ⟶ B} (hf : categoricalEquivalences f) :
    SimplicialMap.IsFullyFaithful f :=
  ((SimplicialFunctor.isGeometricEquivalence_iff (coherentRealization.map f)).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2 hf)).1

private theorem isFullyFaithful_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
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

private theorem isFullyFaithful_of_comp_right {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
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

private theorem isIdempotentComplete_of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {e : C ⟶ D} (he : categoricalEquivalences e) (hC : IsIdempotentComplete C) :
    IsIdempotentComplete D := by
  have hColC := ((isIdempotentComplete_tfae (C := C)).out 1 2).1 hC
  exact ((isIdempotentComplete_tfae (C := D)).out 2 1).1 fun F ↦
    exists_colimitDiagram_of_categoricalEquivalences he hColC F

private theorem isEssentiallySmallQuasicategory_of_categoricalEquivalences
    {C D : SSet.{u}} {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : IsEssentiallySmallQuasicategory.{v} C) :
    IsEssentiallySmallQuasicategory.{v} D := by
  obtain ⟨B, hSmall, hQ, f, hf⟩ := hC
  exact ⟨B, hSmall, hQ, f ≫ e, categoricalEquivalences.comp_mem _ _ hf he⟩

private theorem hasSmallKappaFilteredColimits_isIdempotentComplete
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

private theorem isSmallKappaContinuous_id {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    IsSmallKappaContinuous.{u, v, w} (𝟙 C) κ :=
  ⟨hC, hC.quasicategory, fun _ c hc ↦ by simpa only [Category.comp_id] using hc⟩

private theorem isSmallKappaContinuous_comp {C D E : SSet.{u}} {κ : Cardinal.{v}}
    {f : C ⟶ D} {g : D ⟶ E}
    (hf : IsSmallKappaContinuous.{u, v, w} f κ)
    (hg : IsSmallKappaContinuous.{u, v, w} g κ) :
    IsSmallKappaContinuous.{u, v, w} (f ≫ g) κ :=
  ⟨hf.domain, hg.codomain, fun hK c hc ↦ by
    rw [← Category.assoc]
    exact hg.preserves_colimit hK (c ≫ f) (hf.preserves_colimit hK c hc)⟩

private theorem isSmallKappaContinuous_of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    IsSmallKappaContinuous.{u, v, w} e κ :=
  ⟨hC, inferInstance, fun _ c hc ↦
    (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc⟩

private theorem isSmallKappaContinuous_iff_of_areHomotopic
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {f g : C ⟶ D} (hfg : AreHomotopic f g) :
    IsSmallKappaContinuous.{u, v, w} f κ ↔ IsSmallKappaContinuous.{u, v, w} g κ := by
  refine ⟨fun hf ↦ ⟨hf.domain, hf.codomain, fun hK c hc ↦
      (isColimitDiagram_iff_of_areHomotopic (hfg.comp_left c)).1 (hf.preserves_colimit hK c hc)⟩,
    fun hg ↦ ⟨hg.domain, hg.codomain, fun hK c hc ↦
      (isColimitDiagram_iff_of_areHomotopic (hfg.symm.comp_left c)).1
        (hg.preserves_colimit hK c hc)⟩⟩

private theorem areHomotopic_vertexIso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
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

private theorem isKappaCompactObject_of_iso {C : SSet.{u}} {κ : Cardinal.{v}}
    {x y : C _⦋0⦌} (h : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hy : IsKappaCompactObject.{u, v, w} κ y) :
    IsKappaCompactObject.{u, v, w} κ x :=
  IsKappaCompactObject.of_retract ⟨h.hom, h.inv, h.hom_inv_id⟩ hy

private theorem preservesKappaCompactObjects_id {C : SSet.{u}} (κ : Cardinal.{v}) :
    PreservesKappaCompactObjects.{u, v, w} κ (𝟙 C) :=
  fun _ hx ↦ hx

private theorem preservesKappaCompactObjects_comp {C D E : SSet.{u}} {κ : Cardinal.{v}}
    {f : C ⟶ D} {g : D ⟶ E}
    (hf : PreservesKappaCompactObjects.{u, v, w} κ f)
    (hg : PreservesKappaCompactObjects.{u, v, w} κ g) :
    PreservesKappaCompactObjects.{u, v, w} κ (f ≫ g) :=
  fun x hx ↦ hg _ (hf x hx)

private theorem preservesKappaCompactObjects_iff_of_areHomotopic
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
    hQCompact.baseChange (isSmallKappaContinuous_of_categoricalEquivalences he hC)
  exact (isKappaCompactObject_iff_isKappaCompactLeftFibration _).2
    ((hZig.isKappaCompactLeftFibration_iff hpx hQ').2 hQ'Compact)

private theorem isKappaCompactObject_map_iff_of_categoricalEquivalences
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

private theorem preservesKappaCompactObjects_of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    PreservesKappaCompactObjects.{u, v, w} κ e :=
  fun x hx ↦ (isKappaCompactObject_map_iff_of_categoricalEquivalences he hC x).2 hx

/-- A categorical equivalence between quasicategories admitting small `κ`-filtered colimits restricts
to a categorical equivalence between their full subcategories of `κ`-compact objects. -/
private def kappaCompactObjectsMap {C D : SSet.{u}} {κ : Cardinal.{v}} (f : C ⟶ D)
    (hf : PreservesKappaCompactObjects.{u, v, w} κ f) :
    (kappaCompactObjects.{u, v, w} C κ : SSet.{u}) ⟶
      (kappaCompactObjects.{u, v, w} D κ : SSet.{u}) :=
  Subcomplex.lift ((kappaCompactObjects.{u, v, w} C κ).ι ≫ f)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      hf x.val ((mem_kappaCompactObjects_obj_zero x.val).1 x.property))

private theorem kappaCompactObjectsMap_ι {C D : SSet.{u}} {κ : Cardinal.{v}} (f : C ⟶ D)
    (hf : PreservesKappaCompactObjects.{u, v, w} κ f) :
    kappaCompactObjectsMap.{u, v, w} f hf ≫ (kappaCompactObjects.{u, v, w} D κ).ι =
      (kappaCompactObjects.{u, v, w} C κ).ι ≫ f :=
  Subcomplex.lift_ι _ _

private theorem categoricalEquivalences_kappaCompactObjectsMap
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

/-- Every `κ`-accessible `∞`-category admits `u`-small `κ`-filtered colimits. -/
theorem IsIndKappaAccessible.hasSmallKappaFilteredColimits {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hC : IsIndKappaAccessible.{u, v} C κ) :
    HasSmallKappaFilteredColimits.{u + 1, v, u} C κ := by
  obtain ⟨C₀, _, e, he⟩ := hC
  exact hasSmallKappaFilteredColimits_of_categoricalEquivalences he
    (hasSmallKappaFilteredColimits_indObjects C₀ hκ)

/-- Every `κ`-accessible `∞`-category is idempotent complete (HTT Remark 5.3.1.10). -/
theorem IsIndKappaAccessible.isIdempotentComplete {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hC : IsIndKappaAccessible.{u, v} C κ) :
    IsIdempotentComplete C :=
  hasSmallKappaFilteredColimits_isIdempotentComplete (hC.hasSmallKappaFilteredColimits hκ)

/-! ### Section 2: `Ind_κ(C₀)^κ` as idempotent completion of `C₀` (HTT Lemma 5.4.2.4) & universal property (HTT Prop. 5.3.5.10) -/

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

/-- Canonical factorization of the Yoneda embedding `C₀↑ ⟶ Ind_κ(C₀)` through the full subcategory
`Ind_κ(C₀)^κ` of `κ`-compact objects. -/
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

/-- **HTT Lemma 5.4.2.4**: for every small quasicategory `C₀` and regular cardinal `κ`, the Yoneda
map `C₀↑ ⟶ Ind_κ(C₀)^κ` satisfies `IsIdempotentCompletion`. -/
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

/-- For every `κ`-accessible `∞`-category `C`, its `κ`-compact objects satisfy both
`IsEssentiallySmallQuasicategory` and `IsIdempotentComplete`
(HTT Proposition 5.4.2.15(2), forward direction). -/
theorem isEssentiallySmallQuasicategory_kappaCompactObjects_of_isIndKappaAccessible
    {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : IsIndKappaAccessible.{u, v} C κ) :
    IsEssentiallySmallQuasicategory.{u} (kappaCompactObjects.{u + 1, v, u} C κ : SSet.{u + 1}) ∧
      IsIdempotentComplete (kappaCompactObjects.{u + 1, v, u} C κ : SSet.{u + 1}) := by
  obtain ⟨C₀, _, e, he⟩ := hC
  let : (kappaCompactObjects.{u + 1, v, u} (indObjects C₀ κ : SSet.{u + 1}) κ :
      SSet.{u + 1}).Quasicategory := quasicategory_kappaCompactObjects _ κ
  let : (kappaCompactObjects.{u + 1, v, u} C κ : SSet.{u + 1}).Quasicategory :=
    quasicategory_kappaCompactObjects C κ
  have hIC := isIdempotentCompletion_indYonedaToCompact C₀ hκ
  have hSmallInd : IsEssentiallySmallQuasicategory.{u}
      (kappaCompactObjects.{u + 1, v, u} (indObjects C₀ κ : SSet.{u + 1}) κ : SSet.{u + 1}) :=
    (hIC.locallySmall_and_essentiallySmall C₀).2
  have heK := categoricalEquivalences_kappaCompactObjectsMap.{u + 1, v, u} he
    (hasSmallKappaFilteredColimits_indObjects C₀ hκ)
  exact ⟨isEssentiallySmallQuasicategory_of_categoricalEquivalences heK hSmallInd,
    isIdempotentComplete_of_categoricalEquivalences heK hIC.isIdempotentComplete⟩

/-- When `C₀` is small and idempotent complete, the Yoneda embedding `C₀↑ ⟶ Ind_κ(C₀)^κ` is a
categorical equivalence (HTT Proposition 5.4.2.15(2), converse direction). -/
theorem categoricalEquivalences_indYonedaToCompact_of_isIdempotentComplete
    (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hIdem : IsIdempotentComplete ((SSet.uliftFunctor.{u + 1, u}).obj C₀)) :
    categoricalEquivalences (indYonedaToCompact C₀ hκ) := by
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  let : (kappaCompactObjects.{u + 1, v, u} (indObjects C₀ κ : SSet.{u + 1}) κ :
      SSet.{u + 1}).Quasicategory := quasicategory_kappaCompactObjects _ κ
  have hId : IsIdempotentCompletion (𝟙 U) :=
    ⟨isFullyFaithful_of_categoricalEquivalences (categoricalEquivalences.id_mem U), hIdem,
      fun y ↦ ⟨y, ⟨Retract.refl _⟩⟩⟩
  obtain ⟨g, hg, hEq⟩ := hId.exists_comparison (isIdempotentCompletion_indYonedaToCompact C₀ hκ)
  rw [Category.id_comp] at hEq
  obtain ⟨k, hgk, hkg⟩ := (categoricalEquivalences_iff_exists_inverse g).1 hg
  apply (categoricalEquivalences_iff_exists_inverse (indYonedaToCompact C₀ hκ)).2
  refine ⟨k, ?_, ?_⟩
  · rw [← post_functionSpaceIsoClass, ← hEq, post_functionSpaceIsoClass]
    exact hgk
  · rw [← pre_functionSpaceIsoClass, ← hEq, pre_functionSpaceIsoClass]
    exact hkg

/-- Bridge to `ZeroToposClassification.IsKappaAccessibleQuasicategory`: every `κ`-accessible
`∞`-category in the literal Ind-presentation sense satisfies the compact-generation
characterization of HTT Proposition 5.4.2.2(3). -/
theorem IsIndKappaAccessible.isKappaAccessibleQuasicategory {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hC : IsIndKappaAccessible.{u, v} C κ) :
    IsKappaAccessibleQuasicategory.{u + 1, v, u} C κ := by
  obtain ⟨C₀, _, e, he⟩ := hC
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  have hSmallU : FunctorToTypes.Small.{u} U := fun d ↦
    @small_of_surjective (C₀.obj d) _ _ ULift.up (fun x ↦ ⟨x.down, rfl⟩)
  refine ⟨hasSmallKappaFilteredColimits_of_categoricalEquivalences he
      (hasSmallKappaFilteredColimits_indObjects C₀ hκ),
    U, inferInstance, hSmallU, printedIndYoneda C₀ hκ ≫ e, ?_, ?_, ?_⟩
  · exact isFullyFaithful_comp (printedIndYoneda_isFullyFaithful C₀ hκ)
      (isFullyFaithful_of_categoricalEquivalences he)
  · intro b
    exact (isKappaCompactObject_map_iff_of_categoricalEquivalences he
      (hasSmallKappaFilteredColimits_indObjects C₀ hκ) _).2
      (isKappaCompactObject_printedIndYonedaVertex hκ b.down)
  · intro x
    have hesse := (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse e).1 he |>.1
    obtain ⟨y₀, ⟨iso⟩⟩ := hesse.mem_essImage (HomotopyCategory.mk x)
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y₀
    let K := printedYonedaDensityIndex C₀ y.val
    let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C₀ y.val
    have hK : IsKappaFiltered K κ :=
      (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension y.val).2
        ((mem_indObjects_obj_zero C₀ κ y.val).1 y.property)
    have hDiag : simplicialRightConeDiagram.app K ≫ printedYonedaDensityCone C₀ y.val =
        (PointwiseKanExtension.linkProjection (printedYonedaEmbedding C₀) (SSet.const y.val) ≫
          printedIndYoneda C₀ hκ) ≫ (indObjects C₀ κ).ι := by
      rw [Category.assoc, printedIndYoneda_ι]
      exact printedYonedaDensityCone_diagram C₀ y.val
    have hApexMem : SSet.yonedaEquiv
        (simplicialRightConePoint.app K ≫ printedYonedaDensityCone C₀ y.val) ∈
        (indObjects C₀ κ).obj (op ⦋0⦌) := by
      rw [printedYonedaDensityCone_apex C₀ y.val, SSet.yonedaEquiv_const]
      exact y.property
    obtain ⟨c, hcBase, hcι⟩ := factor_cone_into_fullSubcategory _ _ _ hDiag hApexMem
    have hcColim : IsColimitDiagram c :=
      isColimitDiagram_of_fullSubcategory_ι _ c
        (hcι.symm ▸ isColimitDiagram_printedYonedaDensityCone C₀ y.val)
    have hcApex : conePoint K ≫ c = SSet.const y := by
      apply (cancel_mono (indObjects C₀ κ).ι).1
      rw [Category.assoc, hcι, printedYonedaDensityCone_apex C₀ y.val, SSet.const_comp]
      rfl
    refine ⟨K, inferInstance, hK,
      PointwiseKanExtension.linkProjection (printedYonedaEmbedding C₀) (SSet.const y.val),
      c ≫ e, ?_, (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hcColim, ?_⟩
    · rw [← Category.assoc, hcBase, Category.assoc]
    · have hVtx : (c ≫ e).app (op ⦋0⦌) (simplicialRightConeVertex K) = e.app (op ⦋0⦌) y := by
        change SSet.yonedaEquiv (conePoint K ≫ c ≫ e) = _
        rw [← Category.assoc, hcApex, SSet.const_comp, SSet.yonedaEquiv_const]
      exact ⟨eqToIso (congrArg HomotopyCategory.mk hVtx) ≪≫ iso⟩

/-! ### Section 3: Universal property of `Ind_κ(C₀)` on `κ`-continuous `κ`-compact-preserving functors -/

section FunctorCategoryEquivalence

/-- Full subcomplex of `(ihom C).obj D` consisting of `κ`-continuous functors. -/
private abbrev kappaContinuousFunctorCategory (κ : Cardinal.{v}) (C D : SSet.{u + 1}) :
    ((ihom C).obj D).Subcomplex :=
  fullSubcategory ((ihom C).obj D) fun f ↦
    IsSmallKappaContinuous.{u + 1, v, u}
      ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv f)) κ

/-- Full subcomplex of `(ihom C).obj D` consisting of `κ`-continuous functors that preserve
`κ`-compact objects. -/
private abbrev accKappaFunctorCategory (κ : Cardinal.{v}) (C D : SSet.{u + 1}) :
    ((ihom C).obj D).Subcomplex :=
  fullSubcategory ((ihom C).obj D) fun f ↦
    let F := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv f)
    IsSmallKappaContinuous.{u + 1, v, u} F κ ∧ PreservesKappaCompactObjects.{u + 1, v, u} κ F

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

/-- Restriction of a `κ`-continuous `κ`-compact-preserving functor family `C ⟶ D` to `C^κ ⟶ D^κ`. -/
private def accKappaRestrict (κ : Cardinal.{v}) (C D : SSet.{u + 1}) :
    (accKappaFunctorCategory κ C D : SSet.{u + 1}) ⟶
      (ihom (kappaCompactObjects.{u + 1, v, u} C κ : SSet.{u + 1})).obj
        (kappaCompactObjects.{u + 1, v, u} D κ : SSet.{u + 1}) :=
  curry (Subcomplex.lift
    (uncurry ((accKappaFunctorCategory κ C D).ι ≫
      (pre (kappaCompactObjects.{u + 1, v, u} C κ).ι).app D))
    (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
      rcases z with ⟨z1, z2⟩
      change IsKappaCompactObject.{u + 1, v, u} κ
        ((uncurry ((accKappaFunctorCategory κ C D).ι ≫
          (pre (kappaCompactObjects.{u + 1, v, u} C κ).ι).app D)).app (op ⦋0⦌) (z1, z2))
      rw [uncurry_app_zero]
      change IsKappaCompactObject.{u + 1, v, u} κ
        (((functionSpaceVertexEquiv _ D).symm
          (((pre (kappaCompactObjects.{u + 1, v, u} C κ).ι).app D).app (op ⦋0⦌) z2.val)).app
          (op ⦋0⦌) z1)
      rw [pre_app_zero]
      exact ((mem_fullSubcategory_obj_zero _ z2.val).1 z2.property).2 z1.val
        ((mem_kappaCompactObjects_obj_zero z1.val).1 z1.property)))

private theorem accKappaRestrict_post (κ : Cardinal.{v}) (C D : SSet.{u + 1}) :
    accKappaRestrict κ C D ≫
        (ihom (kappaCompactObjects.{u + 1, v, u} C κ : SSet.{u + 1})).map
          (kappaCompactObjects.{u + 1, v, u} D κ).ι =
      (accKappaFunctorCategory κ C D).ι ≫
        (pre (kappaCompactObjects.{u + 1, v, u} C κ).ι).app D := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, accKappaRestrict, MonoidalClosed.uncurry_curry,
    Subcomplex.lift_ι]

/-- For a full subcategory `A ⊆ X` and a categorical equivalence `Φ : X ⟶ Y` between
quasicategories, if `B ⊆ Y` matches `A` on vertices (`x ∈ A ↔ Φ(x) ∈ B`), then the restriction
`A ⟶ B` is a categorical equivalence. -/
private theorem categoricalEquivalences_fullSubcategory_of_iff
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

/-- **HTT Proposition 5.3.5.10** (for `Ind_κ(C₀)`): restriction along `j : C₀↑ ⟶ Ind_κ(C₀)` gives
a categorical equivalence `Fun^{κ-cont}(Ind_κ(C₀), D) ⟶ Fun(C₀↑, D)` whenever `D` admits
`u`-small `κ`-filtered colimits. -/
private theorem categoricalEquivalences_indContinuousRestrict
    (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ) :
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
    · have hcont : IsSmallKappaContinuous.{u + 1, v, u}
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

/-- On `Ind_κ(C₀)`, restricting `κ`-continuous `κ`-compact-preserving functors `Ind_κ(C₀) ⟶ D`
to `Ind_κ(C₀)^κ ⟶ D^κ` is a categorical equivalence. -/
private theorem categoricalEquivalences_accKappaRestrict_ind
    (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ) :
    categoricalEquivalences (accKappaRestrict κ (indObjects C₀ κ : SSet.{u + 1}) D) := by
  let : D.Quasicategory := hD.quasicategory
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  let I := (indObjects C₀ κ : SSet.{u + 1})
  let IK := (kappaCompactObjects.{u + 1, v, u} I κ : SSet.{u + 1})
  let DK := (kappaCompactObjects.{u + 1, v, u} D κ : SSet.{u + 1})
  let : IK.Quasicategory := quasicategory_kappaCompactObjects I κ
  let : DK.Quasicategory := quasicategory_kappaCompactObjects D κ
  have hIC := isIdempotentCompletion_indYonedaToCompact C₀ hκ
  have hDKIdem : IsIdempotentComplete DK := by
    let PD : ObjectProperty D.HomotopyCategory :=
      fun X ↦ IsKappaCompactObject.{u + 1, v, u} κ (HomotopyCategory.objEquiv X)
    let : PD.IsStableUnderRetracts := ⟨fun r hy ↦ IsKappaCompactObject.of_retract r hy⟩
    exact (hasSmallKappaFilteredColimits_isIdempotentComplete hD).fullSubcategory PD
  have hRight : categoricalEquivalences ((pre (indYonedaToCompact C₀ hκ)).app DK) :=
    (isCategoricalEquivalence_pre_idempotentCompletion (indYonedaToCompact C₀ hκ)
      hIC.isFullyFaithful hIC.isIdempotentComplete hDKIdem hIC.retractDense).categoricalEquivalences
  let Q : ObjectProperty ((ihom U).obj D).HomotopyCategory :=
    fun g ↦ ∀ x : U _⦋0⦌, IsKappaCompactObject.{u + 1, v, u} κ
      (((functionSpaceVertexEquiv U D).symm (HomotopyCategory.objEquiv g)).app (op ⦋0⦌) x)
  let postIso : ((ihom U).obj DK) ≅ (fullSubcategory ((ihom U).obj D) Q : SSet.{u + 1}) :=
    { hom := Subcomplex.lift ((ihom U).map (kappaCompactObjects.{u + 1, v, u} D κ).ι) (by
        rintro d _ ⟨σ, rfl⟩
        rw [mem_fullSubcategory_obj]
        intro a x
        change IsKappaCompactObject.{u + 1, v, u} κ
          (((functionSpaceVertexEquiv U D).symm
            (((ihom U).obj D).map a.op
              (((ihom U).map (kappaCompactObjects.{u + 1, v, u} D κ).ι).app d σ))).app (op ⦋0⦌) x)
        have hPostV : (functionSpaceVertexEquiv U D).symm
            (((ihom U).obj D).map a.op
              (((ihom U).map (kappaCompactObjects.{u + 1, v, u} D κ).ι).app d σ)) =
            (functionSpaceVertexEquiv U DK).symm (((ihom U).obj DK).map a.op σ) ≫
              (kappaCompactObjects.{u + 1, v, u} D κ).ι := by
          rw [← NatTrans.naturality_apply ((ihom U).map (kappaCompactObjects.{u + 1, v, u} D κ).ι)]
          exact ihom_map_app_zero (kappaCompactObjects.{u + 1, v, u} D κ).ι _
        rw [hPostV]
        exact (mem_kappaCompactObjects_obj_zero _).1
          (((functionSpaceVertexEquiv U DK).symm (((ihom U).obj DK).map a.op σ)).app (op ⦋0⦌) x).property)
      inv := curry (Subcomplex.lift (uncurry (fullSubcategory ((ihom U).obj D) Q).ι)
        (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
          rcases z with ⟨z1, z2⟩
          change IsKappaCompactObject.{u + 1, v, u} κ
            ((uncurry (fullSubcategory ((ihom U).obj D) Q).ι).app (op ⦋0⦌) (z1, z2))
          rw [uncurry_app_zero]
          exact ((mem_fullSubcategory_obj_zero Q z2.val).1 z2.property) z1))
      hom_inv_id := by
        apply MonoidalClosed.uncurry_injective
        apply (cancel_mono (kappaCompactObjects.{u + 1, v, u} D κ).ι).1
        have hHom : Subcomplex.lift ((ihom U).map (kappaCompactObjects.{u + 1, v, u} D κ).ι)
            (by
              rintro d _ ⟨σ, rfl⟩
              rw [mem_fullSubcategory_obj]
              intro a x
              change IsKappaCompactObject.{u + 1, v, u} κ
                (((functionSpaceVertexEquiv U D).symm
                  (((ihom U).obj D).map a.op
                    (((ihom U).map (kappaCompactObjects.{u + 1, v, u} D κ).ι).app d σ))).app (op ⦋0⦌) x)
              have hPostV : (functionSpaceVertexEquiv U D).symm
                  (((ihom U).obj D).map a.op
                    (((ihom U).map (kappaCompactObjects.{u + 1, v, u} D κ).ι).app d σ)) =
                  (functionSpaceVertexEquiv U DK).symm (((ihom U).obj DK).map a.op σ) ≫
                    (kappaCompactObjects.{u + 1, v, u} D κ).ι := by
                rw [← NatTrans.naturality_apply ((ihom U).map (kappaCompactObjects.{u + 1, v, u} D κ).ι)]
                exact ihom_map_app_zero (kappaCompactObjects.{u + 1, v, u} D κ).ι _
              rw [hPostV]
              exact (mem_kappaCompactObjects_obj_zero _).1
                (((functionSpaceVertexEquiv U DK).symm (((ihom U).obj DK).map a.op σ)).app (op ⦋0⦌) x).property) ≫
            (fullSubcategory ((ihom U).obj D) Q).ι =
            (ihom U).map (kappaCompactObjects.{u + 1, v, u} D κ).ι := Subcomplex.lift_ι _ _
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc,
          Subcomplex.lift_ι, ← MonoidalClosed.uncurry_natural_left, hHom,
          ← Category.id_comp ((ihom U).map (kappaCompactObjects.{u + 1, v, u} D κ).ι),
          MonoidalClosed.uncurry_natural_right]
      inv_hom_id := by
        apply (cancel_mono (fullSubcategory ((ihom U).obj D) Q).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Subcomplex.lift_ι] }
  let PSub : ObjectProperty (kappaContinuousFunctorCategory κ I D : SSet.{u + 1}).HomotopyCategory :=
    fun v ↦ PreservesKappaCompactObjects.{u + 1, v, u} κ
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
      change IsKappaCompactObject.{u + 1, v, u} κ
        (((functionSpaceVertexEquiv U D).symm (Φ.app (op ⦋0⦌) v)).app (op ⦋0⦌) x)
      rw [hΦv]
      exact hPres _ (isKappaCompactObject_printedIndYonedaVertex hκ x.down)
    · intro hQ x hx
      let xK : IK _⦋0⦌ := ⟨x, (mem_kappaCompactObjects_obj_zero x).2 hx⟩
      obtain ⟨c, ⟨rK⟩⟩ := hIC.retractDense xK
      have hObj1 : (SSet.mapHomotopyCategory (kappaCompactObjects.{u + 1, v, u} I κ).ι).obj
          (HomotopyCategory.mk xK) = HomotopyCategory.mk x := rfl
      have hObj2 : (SSet.mapHomotopyCategory (kappaCompactObjects.{u + 1, v, u} I κ).ι).obj
          (HomotopyCategory.mk ((indYonedaToCompact C₀ hκ).app (op ⦋0⦌) c)) =
          HomotopyCategory.mk ((printedIndYoneda C₀ hκ).app (op ⦋0⦌) c) :=
        congrArg HomotopyCategory.mk (congrArg (fun k ↦ k.app (op ⦋0⦌) c)
          (indYonedaToCompact_ι C₀ hκ))
      let rI : Retract (HomotopyCategory.mk x)
          (HomotopyCategory.mk ((printedIndYoneda C₀ hκ).app (op ⦋0⦌) c)) :=
        { i := (eqToIso hObj1).inv ≫
            (SSet.mapHomotopyCategory (kappaCompactObjects.{u + 1, v, u} I κ).ι).map rK.i ≫
            (eqToIso hObj2).hom
          r := (eqToIso hObj2).inv ≫
            (SSet.mapHomotopyCategory (kappaCompactObjects.{u + 1, v, u} I κ).ι).map rK.r ≫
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
      have hFc : IsKappaCompactObject.{u + 1, v, u} κ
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
  have hPostIsoHom : IsIso postIso.hom := Iso.isIso_hom postIso
  have hPostIsoInv : IsIso postIso.inv := Iso.isIso_inv postIso
  have hAccIsoHom : IsIso accIso.hom := Iso.isIso_hom accIso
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
        (ihom U).map (kappaCompactObjects.{u + 1, v, u} D κ).ι := by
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

/-- For any `κ`-accessible `C` and any `D` admitting `u`-small `κ`-filtered colimits, restriction
`accKappaRestrict κ C D : Fun^{κ-Acc}(C, D) ⟶ Fun(C^κ, D^κ)` is a categorical equivalence. -/
private theorem categoricalEquivalences_accKappaRestrict
    {C D : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : IsIndKappaAccessible.{u, v} C κ)
    (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ) :
    categoricalEquivalences (accKappaRestrict κ C D) := by
  let : D.Quasicategory := hD.quasicategory
  obtain ⟨C₀, _, e, he⟩ := hC
  let I := (indObjects C₀ κ : SSet.{u + 1})
  let hI := hasSmallKappaFilteredColimits_indObjects C₀ hκ
  let IK := (kappaCompactObjects.{u + 1, v, u} I κ : SSet.{u + 1})
  let CK := (kappaCompactObjects.{u + 1, v, u} C κ : SSet.{u + 1})
  let DK := (kappaCompactObjects.{u + 1, v, u} D κ : SSet.{u + 1})
  let : IK.Quasicategory := quasicategory_kappaCompactObjects I κ
  let : CK.Quasicategory := quasicategory_kappaCompactObjects C κ
  let : DK.Quasicategory := quasicategory_kappaCompactObjects D κ
  let hePres : PreservesKappaCompactObjects.{u + 1, v, u} κ e :=
    preservesKappaCompactObjects_of_categoricalEquivalences he hI
  let eK : IK ⟶ CK := kappaCompactObjectsMap.{u + 1, v, u} e hePres
  have heK : categoricalEquivalences eK :=
    categoricalEquivalences_kappaCompactObjectsMap.{u + 1, v, u} he hI
  have hPreE : categoricalEquivalences ((pre e).app D) :=
    (SSet.categoricalEquivalences_iff_pre e).1 he D
  have hPreEK : categoricalEquivalences ((pre eK).app DK) :=
    (SSet.categoricalEquivalences_iff_pre eK).1 heK DK
  have hPQ : ∀ v : ((ihom C).obj D) _⦋0⦌,
      (let F := (functionSpaceVertexEquiv C D).symm v
       IsSmallKappaContinuous.{u + 1, v, u} F κ ∧ PreservesKappaCompactObjects.{u + 1, v, u} κ F) ↔
      (let G := (functionSpaceVertexEquiv I D).symm (((pre e).app D).app (op ⦋0⦌) v)
       IsSmallKappaContinuous.{u + 1, v, u} G κ ∧ PreservesKappaCompactObjects.{u + 1, v, u} κ G) := by
    intro v
    let F := (functionSpaceVertexEquiv C D).symm v
    change (IsSmallKappaContinuous.{u + 1, v, u} F κ ∧ PreservesKappaCompactObjects.{u + 1, v, u} κ F) ↔
      (IsSmallKappaContinuous.{u + 1, v, u}
          ((functionSpaceVertexEquiv I D).symm (((pre e).app D).app (op ⦋0⦌) v)) κ ∧
        PreservesKappaCompactObjects.{u + 1, v, u} κ
          ((functionSpaceVertexEquiv I D).symm (((pre e).app D).app (op ⦋0⦌) v)))
    rw [pre_app_zero]
    obtain ⟨g, hge, heg⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
    have hg : categoricalEquivalences g :=
      (categoricalEquivalences_iff_exists_inverse g).2 ⟨e, heg, hge⟩
    have hCCol := hasSmallKappaFilteredColimits_of_categoricalEquivalences he hI
    constructor
    · rintro ⟨hFcont, hFpres⟩
      exact ⟨isSmallKappaContinuous_comp (isSmallKappaContinuous_of_categoricalEquivalences he hI) hFcont,
        preservesKappaCompactObjects_comp hePres hFpres⟩
    · rintro ⟨hEFcont, hEFpres⟩
      have hGcont := isSmallKappaContinuous_of_categoricalEquivalences hg hCCol
      have hGpres := preservesKappaCompactObjects_of_categoricalEquivalences hg hCCol
      have hGEF : AreHomotopic (g ≫ (e ≫ F)) F := by
        rw [← Category.assoc]
        simpa only [Category.id_comp] using
          ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heg).comp_right F
      exact ⟨(isSmallKappaContinuous_iff_of_areHomotopic hGEF).1
          (isSmallKappaContinuous_comp hGcont hEFcont),
        (preservesKappaCompactObjects_iff_of_areHomotopic hGEF).1
          (preservesKappaCompactObjects_comp hGpres hEFpres)⟩
  have hQiso : ∀ {y₁ y₂ : ((ihom I).obj D) _⦋0⦌},
      Nonempty (HomotopyCategory.mk y₁ ≅ HomotopyCategory.mk y₂) →
      ((let G := (functionSpaceVertexEquiv I D).symm y₁
        IsSmallKappaContinuous.{u + 1, v, u} G κ ∧ PreservesKappaCompactObjects.{u + 1, v, u} κ G) ↔
       (let G := (functionSpaceVertexEquiv I D).symm y₂
        IsSmallKappaContinuous.{u + 1, v, u} G κ ∧ PreservesKappaCompactObjects.{u + 1, v, u} κ G)) := by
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
    have : Mono ((ihom IK).map (kappaCompactObjects.{u + 1, v, u} D κ).ι) :=
      CategoryTheory.Functor.map_mono _ _
    apply (cancel_mono ((ihom IK).map (kappaCompactObjects.{u + 1, v, u} D κ).ι)).1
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

end FunctorCategoryEquivalence

/-! ### Section 4: `Acc_κ`, the functor `θ : Acc_κ ⟶ Cat̂_∞`, and full faithfulness (HTT Prop. 5.4.2.15(1)) -/

/-- Objects of `Acc_κ`: `κ`-accessible `∞`-categories in `Cat̂_∞` (HTT Definition 5.4.2.14). -/
@[expose]
def AccKappaObject (κ : Cardinal.{v}) : Type (u + 2) :=
  { C : SmallQuasicategory.{u + 1} // IsIndKappaAccessible.{u, v} C.1 κ }

/-- The Hom Kan complex of `Acc_κ`: the full subcomplex of `(C ⟶[SSet.{u + 2}] D)` spanned by
`κ`-continuous functors preserving `κ`-compact objects (HTT Definition 5.4.2.14). -/
@[expose]
def accKappaHom (κ : Cardinal.{v}) (C D : AccKappaObject.{u, v} κ) :
    (C.1 ⟶[SSet.{u + 2}] D.1).Subcomplex :=
  fullSubcategory (C.1 ⟶[SSet.{u + 2}] D.1) fun v ↦
    let f := catInfinity.homVertexEquiv C.1 D.1 (HomotopyCategory.objEquiv v)
    IsSmallKappaContinuous.{u + 1, v, u} f κ ∧ PreservesKappaCompactObjects.{u + 1, v, u} κ f

@[simp]
theorem mem_accKappaHom_zero (κ : Cardinal.{v}) (C D : AccKappaObject.{u, v} κ)
    (v : (C.1 ⟶[SSet.{u + 2}] D.1) _⦋0⦌) :
    v ∈ (accKappaHom κ C D).obj (op ⦋0⦌) ↔
      IsSmallKappaContinuous.{u + 1, v, u} (catInfinity.homVertexEquiv C.1 D.1 v) κ ∧
        PreservesKappaCompactObjects.{u + 1, v, u} κ (catInfinity.homVertexEquiv C.1 D.1 v) :=
  mem_fullSubcategory_obj_zero _ v

private theorem homIsoULiftEquivalenceCore_app_zero {C D : SmallQuasicategory.{u + 1}}
    (x : (C ⟶[SSet.{u + 2}] D) _⦋0⦌) :
    ((equivalenceCore ((ihom C.1).obj D.1)).ι.app (op ⦋0⦌)
      ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) x).down) =
      functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D x) := by
  let φ := simplicialULiftExpComparison.{u + 1, u + 2} C.1 D.1
  have : IsIso φ := isIso_simplicialULiftExpComparison.{u + 1, u + 2} C.1 D.1
  have hComp := catInfinity.homIsoULiftEquivalenceCore_hom_comp C D
  have hFun : ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCore ((ihom C.1).obj D.1)).ι).app (op ⦋0⦌)
      ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) x) =
      ULift.up (functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D x)) := by
    apply ((mono_iff_injective (φ.app (op ⦋0⦌))).1 ((NatTrans.mono_iff_mono_app φ).1 inferInstance _))
    have hL : φ.app (op ⦋0⦌) (((SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCore ((ihom C.1).obj D.1)).ι).app (op ⦋0⦌)
        ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) x)) =
        (catInfinity.homInclusion C D).app (op ⦋0⦌) x := by
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom (NatTrans.congr_app hComp (op ⦋0⦌)) x
    rw [hL, catInfinity.homInclusion_app_vertex x]
    exact (simplicialULiftExpComparison_vertex (catInfinity.homVertexEquiv C D x)).symm
  exact congrArg ULift.down hFun

private theorem areHomotopic_of_catInfinityHom_edge {C D : SmallQuasicategory.{u + 1}}
    {v w : (C ⟶[SSet.{u + 2}] D) _⦋0⦌} (e : (C ⟶[SSet.{u + 2}] D).Edge v w) :
    AreHomotopic (catInfinity.homVertexEquiv C D v) (catInfinity.homVertexEquiv C D w) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let eU := (catInfinity.homIsoULiftEquivalenceCore C D).hom
  let eCore := e.map eU
  let eDown : (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u + 1}).Edge
      (eU.app (op ⦋0⦌) v).down (eU.app (op ⦋0⦌) w).down :=
    Edge.mk eCore.edge.down (congrArg ULift.down eCore.src_eq) (congrArg ULift.down eCore.tgt_eq)
  let eFun := eDown.map (equivalenceCore ((ihom C.1).obj D.1)).ι
  have hFunIso : IsIso (HomotopyCategory.homMk eFun) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk eFun).1 eDown.edge.property
  have hvEq (x : (C ⟶[SSet.{u + 2}] D) _⦋0⦌) :
      ((equivalenceCore ((ihom C.1).obj D.1)).ι.app (op ⦋0⦌) (eU.app (op ⦋0⦌) x).down) =
        (functorSimplicialSetVertexEquiv C.1 D.1).symm (catInfinity.homVertexEquiv C D x) :=
    homIsoULiftEquivalenceCore_app_zero x
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hvEq v).symm) ≪≫
    asIso (HomotopyCategory.homMk eFun) ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hvEq w))⟩

private theorem mem_equivalenceCore_fullSubcategory_of_ambient
    {X : SSet.{u}} [X.Quasicategory] (P : ObjectProperty X.HomotopyCategory)
    {d : SimplexCategoryᵒᵖ} (s : (fullSubcategory X P : SSet.{u}).obj d)
    (hs : s.val ∈ (equivalenceCore X).obj d) :
    s ∈ (equivalenceCore (fullSubcategory X P : SSet.{u})).obj d := by
  have hRefl := (isFullyFaithful_fullSubcategory_ι P).ordinary.some.reflectsIsomorphisms
  intro θ
  have h1 : IsIso (HomotopyCategory.homMk (Edge.mk' (X.map θ.op s.val))) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk _).1 (edge_mem_equivalenceCore_iff.2 (hs θ))
  have h2 : IsIso (HomotopyCategory.homMk
      (Edge.mk' ((fullSubcategory X P : SSet.{u}).map θ.op s))) := by
    have : IsIso ((SSet.mapHomotopyCategory (fullSubcategory X P).ι).map
        (HomotopyCategory.homMk (Edge.mk' ((fullSubcategory X P : SSet.{u}).map θ.op s)))) := h1
    exact isIso_of_reflects_iso _ (SSet.mapHomotopyCategory (fullSubcategory X P).ι)
  exact edge_mem_equivalenceCore_iff.1 ((edge_mem_equivalenceCore_iff_isIso_homMk _).2 h2)

private theorem mem_equivalenceCore_ambient_of_fullSubcategory
    {X : SSet.{u}} [X.Quasicategory] (P : ObjectProperty X.HomotopyCategory)
    {d : SimplexCategoryᵒᵖ} (s : (fullSubcategory X P : SSet.{u}).obj d)
    (hs : s ∈ (equivalenceCore (fullSubcategory X P : SSet.{u})).obj d) :
    s.val ∈ (equivalenceCore X).obj d := by
  intro θ
  have h1 : IsIso (HomotopyCategory.homMk
      (Edge.mk' ((fullSubcategory X P : SSet.{u}).map θ.op s))) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk _).1 (edge_mem_equivalenceCore_iff.2 (hs θ))
  have h2 : IsIso (HomotopyCategory.homMk (Edge.mk' (X.map θ.op s.val))) :=
    CategoryTheory.Functor.map_isIso (SSet.mapHomotopyCategory (fullSubcategory X P).ι)
      (HomotopyCategory.homMk (Edge.mk' ((fullSubcategory X P : SSet.{u}).map θ.op s)))
  exact edge_mem_equivalenceCore_iff.1 ((edge_mem_equivalenceCore_iff_isIso_homMk _).2 h2)

private def fullSubcategoryCoreIsoOfAmbient
    {X : SSet.{u + 2}} {E : SSet.{u + 1}} [E.Quasicategory]
    (PX : ObjectProperty X.HomotopyCategory) (PE : ObjectProperty E.HomotopyCategory)
    (e : X ≅ (SSet.uliftFunctor.{u + 2, u + 1}).obj (equivalenceCore E : SSet.{u + 1}))
    (hCompat : ∀ x : X _⦋0⦌,
      PX (HomotopyCategory.mk x) ↔
        PE (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) x).down.val)) :
    (fullSubcategory X PX : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (fullSubcategory E PE : SSet.{u + 1}) : SSet.{u + 1}) where
  hom :=
    { app := fun d ↦ ↾fun x ↦ ULift.up ⟨⟨(e.hom.app d x.val).down.val, by
        rw [mem_fullSubcategory_obj]
        intro i
        have hv : X.map i.op x.val ∈ (fullSubcategory X PX).obj (op ⦋0⦌) :=
          ((fullSubcategory X PX : SSet.{u + 2}).map i.op x).property
        have hEq : E.map i.op (e.hom.app d x.val).down.val =
            (e.hom.app (op ⦋0⦌) (X.map i.op x.val)).down.val :=
          congrArg (fun z ↦ z.down.val) (NatTrans.naturality_apply e.hom i.op x.val).symm
        rw [hEq]
        exact (hCompat (X.map i.op x.val)).1 ((mem_fullSubcategory_obj_zero PX _).1 hv)⟩,
        mem_equivalenceCore_fullSubcategory_of_ambient PE _ (e.hom.app d x.val).down.property⟩
      naturality := fun _ _ f ↦ by
        ext x
        apply ULift.ext; apply Subtype.ext; apply Subtype.ext
        exact congrArg (fun z ↦ z.down.val) (NatTrans.naturality_apply e.hom f x.val) }
  inv :=
    { app := fun d ↦ ↾fun x ↦ ⟨e.inv.app d (ULift.up ⟨x.down.val.val,
        mem_equivalenceCore_ambient_of_fullSubcategory PE x.down.val x.down.property⟩), by
        rw [mem_fullSubcategory_obj]
        intro i
        let y : X _⦋0⦌ := e.inv.app (op ⦋0⦌) (ULift.up ⟨((fullSubcategory E PE : SSet.{u + 1}).map i.op x.down.val).val,
          mem_equivalenceCore_ambient_of_fullSubcategory PE _
            ((equivalenceCore (fullSubcategory E PE : SSet.{u + 1}) : SSet.{u + 1}).map i.op x.down).property⟩)
        have hnat : X.map i.op (e.inv.app d (ULift.up ⟨x.down.val.val,
            mem_equivalenceCore_ambient_of_fullSubcategory PE x.down.val x.down.property⟩)) = y :=
          (NatTrans.naturality_apply e.inv i.op _).symm
        rw [hnat]
        have hy : (e.hom.app (op ⦋0⦌) y).down.val =
            ((fullSubcategory E PE : SSet.{u + 1}).map i.op x.down.val).val :=
          congrArg (fun z ↦ z.down.val)
            (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _)
        exact (hCompat y).2 (hy.symm ▸ (mem_fullSubcategory_obj_zero PE _).1
          ((fullSubcategory E PE : SSet.{u + 1}).map i.op x.down.val).property)⟩
      naturality := fun _ _ f ↦ by
        ext x
        apply Subtype.ext
        have h := e.inv.naturality f
        exact congrArg (fun φ ↦ φ (ULift.up ⟨x.down.val.val,
          mem_equivalenceCore_ambient_of_fullSubcategory PE x.down.val x.down.property⟩)) h }
  hom_inv_id := by
    ext d x
    apply Subtype.ext
    have h := NatTrans.congr_app e.hom_inv_id d
    exact congrArg (fun φ ↦ φ x.val) h
  inv_hom_id := by
    ext d x
    apply ULift.ext; apply Subtype.ext; apply Subtype.ext
    have h := NatTrans.congr_app e.inv_hom_id d
    exact congrArg (fun φ ↦ (φ (ULift.up ⟨x.down.val.val,
      mem_equivalenceCore_ambient_of_fullSubcategory PE x.down.val x.down.property⟩)).down.val) h

/-- Identification of `accKappaHom κ C D` with the universe lift of the equivalence core of
`accKappaFunctorCategory κ C.1.1 D.1.1`. -/
private def accKappaHomIso (κ : Cardinal.{v}) (C D : AccKappaObject.{u, v} κ) :
    (accKappaHom κ C D : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (accKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}) : SSet.{u + 1}) :=
  letI : C.1.1.Quasicategory := C.1.2
  letI : D.1.1.Quasicategory := D.1.2
  fullSubcategoryCoreIsoOfAmbient _ _ (catInfinity.homIsoULiftEquivalenceCore C.1 D.1) fun x ↦ by
    have hZero : ((catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom.app (op ⦋0⦌) x).down.val =
        functionSpaceVertexEquiv C.1.1 D.1.1 (catInfinity.homVertexEquiv C.1 D.1 x) :=
      homIsoULiftEquivalenceCore_app_zero (C := C.1) (D := D.1) x
    change (IsSmallKappaContinuous.{u + 1, v, u} (catInfinity.homVertexEquiv C.1 D.1 x) κ ∧
        PreservesKappaCompactObjects.{u + 1, v, u} κ (catInfinity.homVertexEquiv C.1 D.1 x)) ↔
      (IsSmallKappaContinuous.{u + 1, v, u}
          ((functionSpaceVertexEquiv C.1.1 D.1.1).symm
            ((catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom.app (op ⦋0⦌) x).down.val) κ ∧
        PreservesKappaCompactObjects.{u + 1, v, u} κ
          ((functionSpaceVertexEquiv C.1.1 D.1.1).symm
            ((catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom.app (op ⦋0⦌) x).down.val))
    rw [hZero, Equiv.symm_apply_apply]

private theorem accKappaHomIso_hom_comp (κ : Cardinal.{v}) (C D : AccKappaObject.{u, v} κ) :
    (accKappaHomIso κ C D).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap (accKappaFunctorCategory κ C.1.1 D.1.1).ι) =
      (accKappaHom κ C D).ι ≫ (catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom := by
  ext d x
  rfl

private theorem kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [hY : Y.KanComplex] :
    X.KanComplex := by
  apply (kanComplex_iff_hornFilling X).2
  intro n i σ
  obtain ⟨τ, hτ⟩ := (kanComplex_iff_hornFilling Y).1 hY n i (σ ≫ e.hom)
  refine ⟨τ ≫ e.inv, ?_⟩
  rw [← Category.assoc, hτ, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Each Hom simplicial set `accKappaHom κ C D` of `Acc_κ` is a Kan complex. -/
theorem kanComplex_accKappaHom (κ : Cardinal.{v}) (C D : AccKappaObject.{u, v} κ) :
    (accKappaHom κ C D : SSet.{u + 2}).KanComplex := by
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let : ((ihom C.1.1).obj D.1.1).Quasicategory := functorSimplicialSet_quasicategory C.1.1 D.1.1
  have : (equivalenceCore (accKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}) :
      SSet.{u + 1}).KanComplex := kanComplex_equivalenceCore _
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore (accKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}) :
        SSet.{u + 1})).KanComplex := (kanComplex_ulift_iff _).2 inferInstance
  exact kanComplex_of_iso (accKappaHomIso κ C D)

private theorem range_eId_le_accKappaHom (κ : Cardinal.{v}) (hκ : κ.IsRegular)
    (C : AccKappaObject.{u, v} κ) :
    Subcomplex.range (eId SSet.{u + 2} C.1) ≤ accKappaHom κ C C :=
  range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
    let : C.1.1.Quasicategory := C.1.2
    have hId : catInfinity.homVertexEquiv C.1 C.1
        (SSet.unitHomEquiv (C.1 ⟶[SSet.{u + 2}] C.1) (eId SSet.{u + 2} C.1)) =
        𝟙 C.1.1 := by
      rw [catInfinity.homVertexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
        ← catInfinity.homPointEquiv_id C.1, Equiv.symm_apply_apply]
    have hV : (eId SSet.{u + 2} C.1).app (op ⦋0⦌) x =
        SSet.unitHomEquiv (C.1 ⟶[SSet.{u + 2}] C.1) (eId SSet.{u + 2} C.1) := by
      have hSub : Subsingleton ((𝟙_ SSet.{u + 2}) _⦋0⦌) :=
        ⟨fun a b ↦ (SSet.yonedaEquiv.symm.injective
          (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext
            (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b)))⟩
      change (eId SSet.{u + 2} C.1).app (op ⦋0⦌) x =
        (eId SSet.{u + 2} C.1).app (op ⦋0⦌) _
      exact congrArg _ (Subsingleton.elim _ _)
    change IsSmallKappaContinuous.{u + 1, v, u}
      (catInfinity.homVertexEquiv C.1 C.1 ((eId SSet.{u + 2} C.1).app (op ⦋0⦌) x)) κ ∧
      PreservesKappaCompactObjects.{u + 1, v, u} κ
        (catInfinity.homVertexEquiv C.1 C.1 ((eId SSet.{u + 2} C.1).app (op ⦋0⦌) x))
    rw [hV, hId]
    exact ⟨isSmallKappaContinuous_id (C.2.hasSmallKappaFilteredColimits hκ),
      preservesKappaCompactObjects_id κ⟩

private theorem range_eComp_le_accKappaHom (κ : Cardinal.{v})
    (C D E : AccKappaObject.{u, v} κ) :
    Subcomplex.range (((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫
        eComp SSet.{u + 2} C.1 D.1 E.1) ≤ accKappaHom κ C E :=
  range_le_fullSubcategory_of_vertices _ _ fun p ↦ by
    have hComp : catInfinity.homVertexEquiv C.1 E.1
        ((eComp SSet.{u + 2} C.1 D.1 E.1).app (op ⦋0⦌) (p.1.val, p.2.val)) =
        catInfinity.homVertexEquiv C.1 D.1 p.1.val ≫
          catInfinity.homVertexEquiv D.1 E.1 p.2.val := by
      have h1 := catInfinity.homVertexEquiv_symm_comp
        (catInfinity.homVertexEquiv C.1 D.1 p.1.val)
        (catInfinity.homVertexEquiv D.1 E.1 p.2.val)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
      exact (congrArg (catInfinity.homVertexEquiv C.1 E.1) h1).trans
        (Equiv.apply_symm_apply _ _)
    change IsSmallKappaContinuous.{u + 1, v, u}
      (catInfinity.homVertexEquiv C.1 E.1
        ((eComp SSet.{u + 2} C.1 D.1 E.1).app (op ⦋0⦌) (p.1.val, p.2.val))) κ ∧
      PreservesKappaCompactObjects.{u + 1, v, u} κ
        (catInfinity.homVertexEquiv C.1 E.1
          ((eComp SSet.{u + 2} C.1 D.1 E.1).app (op ⦋0⦌) (p.1.val, p.2.val)))
    rw [hComp]
    have hp1 := (mem_accKappaHom_zero κ C D p.1.val).1 p.1.property
    have hp2 := (mem_accKappaHom_zero κ D E p.2.val).1 p.2.property
    exact ⟨isSmallKappaContinuous_comp hp1.1 hp2.1,
      preservesKappaCompactObjects_comp hp1.2 hp2.2⟩

/-- Locally Kan `SSet.{u + 2}`-enriched category structure on `AccKappaObject κ`
(HTT Definition 5.4.2.14). -/
@[instance_reducible]
def accKappaEnrichedCategory (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    EnrichedCategory SSet.{u + 2} (AccKappaObject.{u, v} κ) where
  Hom C D := (accKappaHom κ C D : SSet.{u + 2})
  id C := Subcomplex.lift (eId SSet.{u + 2} C.1) (range_eId_le_accKappaHom κ hκ C)
  comp C D E := Subcomplex.lift
    (((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1)
    (range_eComp_le_accKappaHom κ C D E)
  id_comp C D := (cancel_mono (accKappaHom κ C D).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have hW : (Subcomplex.lift (eId SSet.{u + 2} C.1) (range_eId_le_accKappaHom κ hκ C) ▷
          (accKappaHom κ C D : SSet.{u + 2})) ≫
        ((accKappaHom κ C C).ι ⊗ₘ (accKappaHom κ C D).ι) =
        eId SSet.{u + 2} C.1 ⊗ₘ (accKappaHom κ C D).ι := by
      rw [MonoidalCategory.tensorHom_def, ← Category.assoc,
        ← MonoidalCategory.comp_whiskerRight, Subcomplex.lift_ι, MonoidalCategory.tensorHom_def]
    rw [← Category.assoc _ ((accKappaHom κ C C).ι ⊗ₘ _), hW]
    have h1 := e_id_comp SSet.{u + 2} C.1 D.1
    calc (λ_ (accKappaHom κ C D : SSet.{u + 2})).inv ≫
          (eId SSet.{u + 2} C.1 ⊗ₘ (accKappaHom κ C D).ι) ≫ eComp SSet.{u + 2} C.1 C.1 D.1
        = (accKappaHom κ C D).ι ≫ (λ_ (C.1 ⟶[SSet.{u + 2}] D.1)).inv ≫
            (eId SSet.{u + 2} C.1 ▷ (C.1 ⟶[SSet.{u + 2}] D.1)) ≫ eComp SSet.{u + 2} C.1 C.1 D.1 := by
          rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← Category.assoc,
            ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, Category.assoc]
      _ = (accKappaHom κ C D).ι := by rw [h1, Category.comp_id]
      _ = 𝟙 _ ≫ (accKappaHom κ C D).ι := (Category.id_comp _).symm)
  comp_id C D := (cancel_mono (accKappaHom κ C D).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have hW : ((accKappaHom κ C D : SSet.{u + 2}) ◁
          Subcomplex.lift (eId SSet.{u + 2} D.1) (range_eId_le_accKappaHom κ hκ D)) ≫
        ((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D D).ι) =
        (accKappaHom κ C D).ι ⊗ₘ eId SSet.{u + 2} D.1 := by
      rw [MonoidalCategory.tensorHom_def', ← Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, Subcomplex.lift_ι, MonoidalCategory.tensorHom_def']
    rw [← Category.assoc _ ((accKappaHom κ C D).ι ⊗ₘ _), hW]
    have h1 := e_comp_id SSet.{u + 2} C.1 D.1
    calc (ρ_ (accKappaHom κ C D : SSet.{u + 2})).inv ≫
          ((accKappaHom κ C D).ι ⊗ₘ eId SSet.{u + 2} D.1) ≫ eComp SSet.{u + 2} C.1 D.1 D.1
        = (accKappaHom κ C D).ι ≫ (ρ_ (C.1 ⟶[SSet.{u + 2}] D.1)).inv ≫
            ((C.1 ⟶[SSet.{u + 2}] D.1) ◁ eId SSet.{u + 2} D.1) ≫ eComp SSet.{u + 2} C.1 D.1 D.1 := by
          rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← Category.assoc,
            ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc, Category.assoc]
      _ = (accKappaHom κ C D).ι := by rw [h1, Category.comp_id]
      _ = 𝟙 _ ≫ (accKappaHom κ C D).ι := (Category.id_comp _).symm)
  assoc B C D E := (cancel_mono (accKappaHom κ B E).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have h1 := e_assoc SSet.{u + 2} B.1 C.1 D.1 E.1
    have hL : ((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫
        ((B.1 ⟶[SSet.{u + 2}] C.1) ◁ eComp SSet.{u + 2} C.1 D.1 E.1) =
        ((accKappaHom κ B C).ι ⊗ₘ
          ((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1) := by
      rw [← Category.comp_id (accKappaHom κ B C).ι, ← MonoidalCategory.tensorHom_comp_tensorHom]
      simp [MonoidalCategory.tensorHom_def]
    have hR : (((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C D).ι) ⊗ₘ (accKappaHom κ D E).ι) ≫
        (eComp SSet.{u + 2} B.1 C.1 D.1 ▷ (D.1 ⟶[SSet.{u + 2}] E.1)) =
        ((((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C D).ι) ≫ eComp SSet.{u + 2} B.1 C.1 D.1) ⊗ₘ
          (accKappaHom κ D E).ι) := by
      rw [← Category.comp_id (accKappaHom κ D E).ι, ← MonoidalCategory.tensorHom_comp_tensorHom]
      simp [MonoidalCategory.tensorHom_def']
    have hWL : ((accKappaHom κ B C : SSet.{u + 2}) ◁
          Subcomplex.lift (((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫
            eComp SSet.{u + 2} C.1 D.1 E.1) (range_eComp_le_accKappaHom κ C D E)) ≫
          ((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C E).ι) =
        (accKappaHom κ B C).ι ⊗ₘ
          (((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1) := by
      rw [MonoidalCategory.tensorHom_def' (accKappaHom κ B C).ι (accKappaHom κ C E).ι,
        ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Subcomplex.lift_ι,
        ← MonoidalCategory.tensorHom_def']
    have hWR : (Subcomplex.lift (((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C D).ι) ≫
            eComp SSet.{u + 2} B.1 C.1 D.1) (range_eComp_le_accKappaHom κ B C D) ▷
            (accKappaHom κ D E : SSet.{u + 2})) ≫
          ((accKappaHom κ B D).ι ⊗ₘ (accKappaHom κ D E).ι) =
        (((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C D).ι) ≫ eComp SSet.{u + 2} B.1 C.1 D.1) ⊗ₘ
          (accKappaHom κ D E).ι := by
      rw [MonoidalCategory.tensorHom_def (accKappaHom κ B D).ι (accKappaHom κ D E).ι,
        ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, Subcomplex.lift_ι,
        ← MonoidalCategory.tensorHom_def]
    rw [← Category.assoc _ ((accKappaHom κ B D).ι ⊗ₘ _), hWR,
      ← Category.assoc _ ((accKappaHom κ B C).ι ⊗ₘ _), hWL]
    calc (α_ _ _ _).inv ≫
          ((((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C D).ι) ≫ eComp SSet.{u + 2} B.1 C.1 D.1) ⊗ₘ
            (accKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} B.1 D.1 E.1
        = ((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫
            (α_ _ _ _).inv ≫ (eComp SSet.{u + 2} B.1 C.1 D.1 ▷ (D.1 ⟶[SSet.{u + 2}] E.1)) ≫
            eComp SSet.{u + 2} B.1 D.1 E.1 := by
          rw [← hR]
          simp only [← Category.assoc]
          rw [MonoidalCategory.associator_inv_naturality]
      _ = ((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫
            ((B.1 ⟶[SSet.{u + 2}] C.1) ◁ eComp SSet.{u + 2} C.1 D.1 E.1) ≫
            eComp SSet.{u + 2} B.1 C.1 E.1 := by rw [h1]
      _ = ((accKappaHom κ B C).ι ⊗ₘ
            (((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1)) ≫
            eComp SSet.{u + 2} B.1 C.1 E.1 := by rw [← Category.assoc, hL])

/-- The locally Kan simplicial category `Acc_κ^Δ` of `κ`-accessible `∞`-categories
(HTT Definition 5.4.2.14). -/
@[expose]
def accKappaSimplicial (κ : Cardinal.{v}) (hκ : κ.IsRegular) : SmallSimplicialCategory.{u + 2} :=
  letI := accKappaEnrichedCategory.{u, v} κ hκ
  EnrichedCat.of SSet.{u + 2} (AccKappaObject.{u, v} κ)

/-- The `∞`-category `Acc_κ = N(Acc_κ^Δ)` of `κ`-accessible `∞`-categories
(HTT Definition 5.4.2.14). -/
@[expose]
def accKappa (κ : Cardinal.{v}) (hκ : κ.IsRegular) : SSet.{u + 2} :=
  simplicialNerveFunctor.obj (accKappaSimplicial.{u, v} κ hκ)

/-- `Acc_κ` is a quasicategory. -/
theorem quasicategory_accKappa (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    (accKappa.{u, v} κ hκ).Quasicategory :=
  letI := accKappaEnrichedCategory.{u, v} κ hκ
  @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} (AccKappaObject.{u, v} κ)) _ _
    (fun C D ↦ kanComplex_accKappaHom κ C D)

/-- The simplicial subcategory inclusion `Acc_κ^Δ ⟶ Cat̂_∞^Δ` (HTT Definition 5.4.2.14). -/
def accKappaInclusionSimplicial (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    accKappaSimplicial.{u, v} κ hκ ⟶ catInfinitySimplicial.{u + 1} :=
  letI := accKappaEnrichedCategory.{u, v} κ hκ
  { obj := fun C ↦ C.1
    map := fun C D ↦ (accKappaHom κ C D).ι
    map_id := fun C ↦ Subcomplex.lift_ι (eId SSet.{u + 2} C.1) (range_eId_le_accKappaHom κ hκ C)
    map_comp := fun C D E ↦ Subcomplex.lift_ι
      (((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1)
      (range_eComp_le_accKappaHom κ C D E) }

/-- The subcategory inclusion `Acc_κ ⟶ Cat̂_∞` (HTT Definition 5.4.2.14). -/
def accKappaInclusion (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    accKappa.{u, v} κ hκ ⟶ largeCatInfinity.{u} :=
  simplicialNerveFunctor.map (accKappaInclusionSimplicial.{u, v} κ hκ)

/-- The object assignment `C ↦ C^κ` of `θ : Acc_κ ⟶ Cat̂_∞`. -/
private def compactObject (κ : Cardinal.{v}) (C : AccKappaObject.{u, v} κ) :
    SmallQuasicategory.{u + 1} :=
  ⟨(kappaCompactObjects.{u + 1, v, u} C.1.1 κ : SSet.{u + 1}),
    @quasicategory_kappaCompactObjects _ C.1.2 κ⟩

/-- Action of `θ_S` on Hom Kan complexes `(accKappaHom κ C D) ⟶ (C^κ ⟶[SSet] D^κ)`. -/
private def compactObjectsHomMap (κ : Cardinal.{v}) (C D : AccKappaObject.{u, v} κ) :
    (accKappaHom κ C D : SSet.{u + 2}) ⟶
      (compactObject κ C ⟶[SSet.{u + 2}] compactObject κ D) :=
  (accKappaHomIso κ C D).hom ≫
    (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (accKappaRestrict κ C.1.1 D.1.1)) ≫
    (catInfinity.homIsoULiftEquivalenceCore (compactObject κ C) (compactObject κ D)).inv

private theorem mono_uliftFunctor_map {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Mono ((SSet.uliftFunctor.{v, u}).map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro a b hab
  have h1 : f.app d a.down = f.app d b.down := congrArg ULift.down hab
  exact ULift.ext (((mono_iff_injective (f.app d)).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance d)) h1)

private theorem simplicialULiftExpComparison_post {X Y Z : SSet.{u}} (f : Y ⟶ Z) :
    (SSet.uliftFunctor.{v, u}).map ((ihom X).map f) ≫ simplicialULiftExpComparison.{u, v} X Z =
      simplicialULiftExpComparison.{u, v} X Y ≫
        (ihom ((SSet.uliftFunctor.{v, u}).obj X)).map ((SSet.uliftFunctor.{v, u}).map f) := by
  let F := SSet.uliftFunctor.{v, u}
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    simplicialULiftExpComparison, MonoidalClosed.uncurry_curry,
    simplicialULiftExpComparison, MonoidalClosed.uncurry_curry,
    Functor.LaxMonoidal.μ_natural_right_assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp]
  congr 1

private theorem uncurry_tensorHom_comp {X Y Z K L : SSet.{u}} (f : K ⟶ (ihom X).obj Y)
    (g : L ⟶ (ihom Y).obj Z) :
    MonoidalClosed.uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X K L).inv ≫ MonoidalClosed.uncurry f ▷ L ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.associator_inv_naturality_right_assoc,
    MonoidalCategory.associator_inv_naturality_middle_assoc,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whisker_exchange_assoc]
  rfl

private theorem compactObjectsHomMap_homInclusion (κ : Cardinal.{v})
    (C D : AccKappaObject.{u, v} κ) :
    compactObjectsHomMap κ C D ≫
        catInfinity.homInclusion (compactObject κ C) (compactObject κ D) ≫
        (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj (compactObject κ C).1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, v, u} D.1.1 κ).ι) =
      (accKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1 ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjects.{u + 1, v, u} C.1.1 κ).ι)).app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1.1) := by
  unfold compactObjectsHomMap
  rw [← catInfinity.homIsoULiftEquivalenceCore_hom_comp (compactObject κ C) (compactObject κ D),
    ← catInfinity.homIsoULiftEquivalenceCore_hom_comp C.1 D.1]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hL : (SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCoreMap (accKappaRestrict κ C.1.1 D.1.1)) ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCore ((ihom (compactObject κ C).1).obj (compactObject κ D).1)).ι =
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCore (accKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1})).ι ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (accKappaRestrict κ C.1.1 D.1.1) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, equivalenceCoreMap_ι]
  rw [← Category.assoc ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCoreMap (accKappaRestrict κ C.1.1 D.1.1))), hL, Category.assoc]
  rw [← simplicialULiftExpComparison_post,
    ← Category.assoc ((SSet.uliftFunctor.{u + 2, u + 1}).map (accKappaRestrict _ _ _)),
    ← CategoryTheory.Functor.map_comp]
  dsimp only [compactObject]
  rw [accKappaRestrict_post, CategoryTheory.Functor.map_comp,
    Category.assoc, simplicialULiftExpComparison_pre]
  have hMid : (accKappaHomIso κ C D).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCore (accKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1})).ι ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (accKappaFunctorCategory κ C.1.1 D.1.1).ι =
      (accKappaHom κ C D).ι ≫ (catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom C.1.1).obj D.1.1)).ι := by
    rw [← CategoryTheory.Functor.map_comp, ← equivalenceCoreMap_ι,
      CategoryTheory.Functor.map_comp, ← Category.assoc, accKappaHomIso_hom_comp, Category.assoc]
  rw [← Category.assoc ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCore (accKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1})).ι),
      ← Category.assoc ((accKappaHomIso κ C D).hom), hMid, Category.assoc, Category.assoc]

/-- The simplicial functor `θ_S : Acc_κ^Δ ⟶ Cat̂_∞^Δ` sending each `κ`-accessible `∞`-category to
its full subcategory of `κ`-compact objects (HTT Proposition 5.4.2.15). -/
def compactObjectsFunctorSimplicial (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    accKappaSimplicial.{u, v} κ hκ ⟶ catInfinitySimplicial.{u + 1} :=
  letI := accKappaEnrichedCategory.{u, v} κ hκ
  { obj := compactObject κ
    map := compactObjectsHomMap κ
    map_id := fun C ↦ by
      have : Mono ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjects.{u + 1, v, u} C.1.1 κ).ι) := mono_uliftFunctor_map _
      have : Mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj (compactObject κ C).1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, v, u} C.1.1 κ).ι)) :=
        CategoryTheory.Functor.map_mono _ _
      apply (cancel_mono (catInfinity.homInclusion (compactObject κ C) (compactObject κ C))).1
      apply (cancel_mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj (compactObject κ C).1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, v, u} C.1.1 κ).ι))).1
      rw [Category.assoc, Category.assoc, compactObjectsHomMap_homInclusion,
        ← Category.assoc (eId SSet.{u + 2} C),
        show eId SSet.{u + 2} C ≫ (accKappaHom κ C C).ι = eId SSet.{u + 2} C.1 from
          Subcomplex.lift_ι (eId SSet.{u + 2} C.1) (range_eId_le_accKappaHom κ hκ C),
        Category.assoc, ← Category.assoc (eId SSet.{u + 2} C.1), catInfinity.eId_homInclusion,
        ← Category.assoc (eId SSet.{u + 2} (compactObject κ C)), catInfinity.eId_homInclusion]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.id, MonoidalClosed.id,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      exact MonoidalCategory.rightUnitor_naturality _
    map_comp := fun C D E ↦ by
      have : Mono ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjects.{u + 1, v, u} E.1.1 κ).ι) := mono_uliftFunctor_map _
      have : Mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj (compactObject κ C).1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, v, u} E.1.1 κ).ι)) :=
        CategoryTheory.Functor.map_mono _ _
      apply (cancel_mono (catInfinity.homInclusion (compactObject κ C) (compactObject κ E))).1
      apply (cancel_mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj (compactObject κ C).1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, v, u} E.1.1 κ).ι))).1
      rw [Category.assoc, Category.assoc, compactObjectsHomMap_homInclusion,
        ← Category.assoc (eComp SSet.{u + 2} C D E),
        show eComp SSet.{u + 2} C D E ≫ (accKappaHom κ C E).ι =
          ((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1 from
          Subcomplex.lift_ι _ (range_eComp_le_accKappaHom κ C D E),
        Category.assoc, Category.assoc, ← Category.assoc (eComp SSet.{u + 2} C.1 D.1 E.1),
        catInfinity.eComp_homInclusion,
        Category.assoc (compactObjectsHomMap κ C D ⊗ₘ compactObjectsHomMap κ D E),
        ← Category.assoc (eComp SSet.{u + 2} (compactObject κ C) (compactObject κ D) (compactObject κ E)),
        catInfinity.eComp_homInclusion]
      apply MonoidalClosed.uncurry_injective
      have hL := compactObjectsHomMap_homInclusion κ C D
      have hR := compactObjectsHomMap_homInclusion κ D E
      have hPost1 : uncurry (compactObjectsHomMap κ C D ≫
          catInfinity.homInclusion (compactObject κ C) (compactObject κ D)) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (kappaCompactObjects.{u + 1, v, u} D.1.1 κ).ι =
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjects.{u + 1, v, u} C.1.1 κ).ι ▷ _) ≫
          uncurry ((accKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1) := by
        have := congrArg MonoidalClosed.uncurry hL
        rw [← Category.assoc (compactObjectsHomMap κ C D),
          ← Category.assoc (accKappaHom κ C D).ι,
          MonoidalClosed.uncurry_natural_right,
          MonoidalClosed.uncurry_natural_left ((accKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1),
          MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalClosed.uncurry_eq] at this
        exact this
      have hPost2 : uncurry (compactObjectsHomMap κ D E ≫
          catInfinity.homInclusion (compactObject κ D) (compactObject κ E)) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (kappaCompactObjects.{u + 1, v, u} E.1.1 κ).ι =
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjects.{u + 1, v, u} D.1.1 κ).ι ▷ _) ≫
          uncurry ((accKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
        have := congrArg MonoidalClosed.uncurry hR
        rw [← Category.assoc (compactObjectsHomMap κ D E),
          ← Category.assoc (accKappaHom κ D E).ι,
          MonoidalClosed.uncurry_natural_right,
          MonoidalClosed.uncurry_natural_left ((accKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1),
          MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalClosed.uncurry_eq] at this
        exact this
      rw [← Category.assoc ((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι),
        ← Category.assoc (compactObjectsHomMap κ C D ⊗ₘ compactObjectsHomMap κ D E),
        MonoidalClosed.uncurry_natural_right,
        MonoidalClosed.uncurry_natural_left (((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫ _),
        MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
        ← MonoidalClosed.uncurry_eq,
        ← Category.assoc ((accKappaHom κ C D).ι ⊗ₘ _),
        MonoidalCategory.tensorHom_comp_tensorHom,
        ← Category.assoc (compactObjectsHomMap κ C D ⊗ₘ _),
        MonoidalCategory.tensorHom_comp_tensorHom,
        uncurry_tensorHom_comp ((accKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1)
          ((accKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1),
        uncurry_tensorHom_comp
          (compactObjectsHomMap κ C D ≫ catInfinity.homInclusion (compactObject κ C) (compactObject κ D))
          (compactObjectsHomMap κ D E ≫ catInfinity.homInclusion (compactObject κ D) (compactObject κ E))]
      calc
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, v, u} C.1.1 κ).ι ▷ _) ≫
            (α_ _ _ _).inv ≫
            (uncurry ((accKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1) ▷ _) ≫
            uncurry ((accKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1)
          = (α_ _ _ _).inv ≫
            ((((SSet.uliftFunctor.{u + 2, u + 1}).map
              (kappaCompactObjects.{u + 1, v, u} C.1.1 κ).ι ▷ _) ≫
              uncurry ((accKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1)) ▷ _) ≫
            uncurry ((accKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
          rw [MonoidalCategory.associator_inv_naturality_left_assoc,
            MonoidalCategory.comp_whiskerRight_assoc]
        _ = (α_ _ _ _).inv ≫
            ((uncurry (compactObjectsHomMap κ C D ≫
              catInfinity.homInclusion (compactObject κ C) (compactObject κ D)) ≫
              (SSet.uliftFunctor.{u + 2, u + 1}).map
                (kappaCompactObjects.{u + 1, v, u} D.1.1 κ).ι) ▷ _) ≫
            uncurry ((accKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
          rw [← hPost1]; rfl
        _ = (α_ _ _ _).inv ≫
            (uncurry (compactObjectsHomMap κ C D ≫
              catInfinity.homInclusion (compactObject κ C) (compactObject κ D)) ▷ _) ≫
            (uncurry (compactObjectsHomMap κ D E ≫
              catInfinity.homInclusion (compactObject κ D) (compactObject κ E)) ≫
              (SSet.uliftFunctor.{u + 2, u + 1}).map
                (kappaCompactObjects.{u + 1, v, u} E.1.1 κ).ι) := by
          rw [MonoidalCategory.comp_whiskerRight_assoc, ← hPost2]
        _ = ((α_ _ _ _).inv ≫
            (uncurry (compactObjectsHomMap κ C D ≫
              catInfinity.homInclusion (compactObject κ C) (compactObject κ D)) ▷ _) ≫
            uncurry (compactObjectsHomMap κ D E ≫
              catInfinity.homInclusion (compactObject κ D) (compactObject κ E))) ≫
            (SSet.uliftFunctor.{u + 2, u + 1}).map
              (kappaCompactObjects.{u + 1, v, u} E.1.1 κ).ι := by
          simp only [Category.assoc] }

/-- The functor `θ : Acc_κ ⟶ Cat̂_∞` (HTT Proposition 5.4.2.15), defined as the simplicial nerve
of `compactObjectsFunctorSimplicial`. -/
def compactObjectsFunctor (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    accKappa.{u, v} κ hκ ⟶ largeCatInfinity.{u} :=
  simplicialNerveFunctor.map (compactObjectsFunctorSimplicial.{u, v} κ hκ)

/-- On objects, `compactObjectsFunctorSimplicial` sends `C ∈ Acc_κ` to its full subcategory `C^κ`
of `κ`-compact objects. -/
theorem compactObjectsFunctorSimplicial_obj (κ : Cardinal.{v}) (hκ : κ.IsRegular)
    (C : AccKappaObject.{u, v} κ) :
    ((compactObjectsFunctorSimplicial.{u, v} κ hκ).obj C).1 =
      (kappaCompactObjects.{u + 1, v, u} C.1.1 κ : SSet.{u + 1}) := by
  unfold compactObjectsFunctorSimplicial compactObject
  rfl

/-- **HTT Proposition 5.4.2.15(1)** (simplicial level): `θ_S : Acc_κ^Δ ⟶ Cat̂_∞^Δ` is fully
faithful (induces weak homotopy equivalences on all Kan mapping spaces). -/
theorem isFullyFaithful_compactObjectsFunctorSimplicial (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    SimplicialFunctor.IsFullyFaithful (compactObjectsFunctorSimplicial.{u, v} κ hκ) := by
  intro C D
  let C' : AccKappaObject.{u, v} κ := C
  let D' : AccKappaObject.{u, v} κ := D
  let : C'.1.1.Quasicategory := C'.1.2
  let : D'.1.1.Quasicategory := D'.1.2
  change IsIso (simplicialGeometricWeakEquivalences.Q.map (compactObjectsHomMap κ C' D'))
  have hWeq : simplicialGeometricWeakEquivalences (compactObjectsHomMap κ C' D') := by
    unfold compactObjectsHomMap
    let : (kappaCompactObjects.{u + 1, v, u} C'.1.1 κ : SSet.{u + 1}).Quasicategory :=
      quasicategory_kappaCompactObjects C'.1.1 κ
    let : (kappaCompactObjects.{u + 1, v, u} D'.1.1 κ : SSet.{u + 1}).Quasicategory :=
      quasicategory_kappaCompactObjects D'.1.1 κ
    let : ((ihom (kappaCompactObjects.{u + 1, v, u} C'.1.1 κ : SSet.{u + 1})).obj
        (kappaCompactObjects.{u + 1, v, u} D'.1.1 κ : SSet.{u + 1})).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    have hCat : categoricalEquivalences (accKappaRestrict κ C'.1.1 D'.1.1) :=
      categoricalEquivalences_accKappaRestrict hκ C'.2 (D'.2.hasSmallKappaFilteredColimits hκ)
    have hCore : HasSimplicialHomotopyInverse
        (equivalenceCoreMap (accKappaRestrict κ C'.1.1 D'.1.1)) :=
      hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hCat
    have hLift : simplicialGeometricWeakEquivalences
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap (accKappaRestrict κ C'.1.1 D'.1.1))) :=
      (simplicialGeometricWeakEquivalences_ulift_iff _).2
        (simplicialGeometricWeakEquivalences_of_homotopyInverse hCore)
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso (accKappaHomIso κ C' D').hom)
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hLift
        (simplicialGeometricWeakEquivalences.of_isIso
          (catInfinity.homIsoULiftEquivalenceCore (compactObject κ C') (compactObject κ D')).inv))
  exact Localization.inverts simplicialGeometricWeakEquivalences.Q
    simplicialGeometricWeakEquivalences _ hWeq

/-- **HTT Proposition 5.4.2.15(1)**: the functor `θ : Acc_κ ⟶ Cat̂_∞` sending a `κ`-accessible
`∞`-category to its full subcategory of `κ`-compact objects is fully faithful. -/
theorem isFullyFaithful_compactObjectsFunctor (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    SimplicialMap.IsFullyFaithful (compactObjectsFunctor.{u, v} κ hκ) := by
  let : ∀ C D : accKappaSimplicial.{u, v} κ hκ, (C ⟶[SSet.{u + 2}] D).KanComplex :=
    fun C D ↦ kanComplex_accKappaHom κ C D
  let : ∀ C D : catInfinitySimplicial.{u + 1}, (C ⟶[SSet.{u + 2}] D).KanComplex :=
    fun C D ↦ catInfinity.kanComplex_hom C D
  exact (SimplicialFunctor.isFullyFaithful_iff_coherentNerve
    (compactObjectsFunctorSimplicial.{u, v} κ hκ)).1
    (isFullyFaithful_compactObjectsFunctorSimplicial κ hκ)

/-! ### Section 5: Essential image of `θ : Acc_κ ⟶ Cat̂_∞` (HTT Proposition 5.4.2.15(2)) -/

private theorem quasicategory_of_iso {X Y : SSet.{u}} (e : X ≅ Y) (hY : Y.Quasicategory) :
    X.Quasicategory where
  hornFilling' n i σ h0 hn := by
    obtain ⟨τ, hτ⟩ := hY.hornFilling h0 hn (σ ≫ e.hom)
    refine ⟨τ ≫ e.inv, ?_⟩
    rw [← Category.assoc, ← hτ, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Shrinking a degreewise `u`-small simplicial set `D : SSet.{u + 1}` to an isomorphic literal
`u`-small simplicial set `C₀ : SSet.{u}`. -/
private def shrinkSSet (D : SSet.{u + 1}) [FunctorToTypes.Small.{u} D] : SSet.{u} where
  obj d := Shrink.{u} (D.obj d)
  map f := ↾fun x ↦ equivShrink.{u} (D.obj _) (D.map f ((equivShrink.{u} (D.obj _)).symm x))
  map_id d := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

private def shrinkSSetIso (D : SSet.{u + 1}) [FunctorToTypes.Small.{u} D] :
    (SSet.uliftFunctor.{u + 1, u}).obj (shrinkSSet D) ≅ D :=
  NatIso.ofComponents
    (fun d ↦ Equiv.toIso
      { toFun := fun x ↦ (equivShrink.{u} (D.obj d)).symm x.down
        invFun := fun y ↦ ULift.up (equivShrink.{u} (D.obj d) y)
        left_inv := fun ⟨x⟩ ↦ by simp
        right_inv := fun y ↦ by simp })
    (fun f ↦ by
      ext ⟨x⟩
      change (equivShrink.{u} (D.obj _)).symm
        (equivShrink.{u} (D.obj _) (D.map f ((equivShrink.{u} (D.obj _)).symm x))) = _
      simp)

/-- **HTT Proposition 5.4.2.15(2)** (categorical-equivalence form): a quasicategory `X ∈ Cat̂_∞`
is categorically equivalent to `C^κ` for some `C ∈ Acc_κ` if and only if `X` is essentially small
and idempotent complete. -/
theorem exists_categoricalEquivalence_kappaCompactObjects_iff (κ : Cardinal.{v}) (hκ : κ.IsRegular)
    (X : SmallQuasicategory.{u + 1}) :
    (∃ (C : AccKappaObject.{u, v} κ)
      (e : (kappaCompactObjects.{u + 1, v, u} C.1.1 κ : SSet.{u + 1}) ⟶ X.1),
        categoricalEquivalences e) ↔
      IsEssentiallySmallQuasicategory.{u} X.1 ∧ IsIdempotentComplete X.1 := by
  let : X.1.Quasicategory := X.2
  constructor
  · rintro ⟨C, e, he⟩
    let : C.1.1.Quasicategory := C.1.2
    let : (kappaCompactObjects.{u + 1, v, u} C.1.1 κ : SSet.{u + 1}).Quasicategory :=
      quasicategory_kappaCompactObjects C.1.1 κ
    obtain ⟨hSmall, hIdem⟩ :=
      isEssentiallySmallQuasicategory_kappaCompactObjects_of_isIndKappaAccessible hκ C.2
    exact ⟨isEssentiallySmallQuasicategory_of_categoricalEquivalences he hSmall,
      isIdempotentComplete_of_categoricalEquivalences he hIdem⟩
  · rintro ⟨⟨D, hSmall, hQD, f, hf⟩, hIdemX⟩
    let : D.Quasicategory := hQD
    let : FunctorToTypes.Small.{u} D := hSmall
    let C₀ : SSet.{u} := shrinkSSet D
    let eShrink : (SSet.uliftFunctor.{u + 1, u}).obj C₀ ≅ D := shrinkSSetIso D
    let : ((SSet.uliftFunctor.{u + 1, u}).obj C₀).Quasicategory :=
      quasicategory_of_iso eShrink hQD
    let : C₀.Quasicategory := (quasicategory_ulift_iff C₀).1 inferInstance
    have hComp : categoricalEquivalences (eShrink.hom ≫ f) :=
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eShrink.hom) hf
    obtain ⟨g, hgf, hfg⟩ := (categoricalEquivalences_iff_exists_inverse (eShrink.hom ≫ f)).1 hComp
    have hg : categoricalEquivalences g :=
      (categoricalEquivalences_iff_exists_inverse g).2 ⟨eShrink.hom ≫ f, hfg, hgf⟩
    have hIdemU : IsIdempotentComplete ((SSet.uliftFunctor.{u + 1, u}).obj C₀) :=
      isIdempotentComplete_of_categoricalEquivalences hg hIdemX
    have hYon : categoricalEquivalences (indYonedaToCompact C₀ hκ) :=
      categoricalEquivalences_indYonedaToCompact_of_isIdempotentComplete C₀ hκ hIdemU
    let : (kappaCompactObjects.{u + 1, v, u} (indObjects C₀ κ : SSet.{u + 1}) κ :
        SSet.{u + 1}).Quasicategory := quasicategory_kappaCompactObjects _ κ
    obtain ⟨jInv, hjj, hjj'⟩ :=
      (categoricalEquivalences_iff_exists_inverse (indYonedaToCompact C₀ hκ)).1 hYon
    have hjInv : categoricalEquivalences jInv :=
      (categoricalEquivalences_iff_exists_inverse jInv).2 ⟨indYonedaToCompact C₀ hκ, hjj', hjj⟩
    let C : AccKappaObject.{u, v} κ :=
      ⟨⟨(indObjects C₀ κ : SSet.{u + 1}), inferInstance⟩,
        ⟨C₀, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩⟩
    exact ⟨C, jInv ≫ eShrink.hom ≫ f, categoricalEquivalences.comp_mem _ _ hjInv hComp⟩

private theorem pi0_mk_eq_of_iso {X Y : SSet.{u}} (e : X ≅ Y) {v w : X _⦋0⦌}
    (h : π₀.mk (e.hom.app (op ⦋0⦌) v) = π₀.mk (e.hom.app (op ⦋0⦌) w)) :
    π₀.mk v = π₀.mk w := by
  have hInv (x : X _⦋0⦌) : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
  rw [← hInv v, ← hInv w]
  exact congrArg (π₀.lift (fun y ↦ π₀.mk (e.inv.app (op ⦋0⦌) y))
    (fun _ _ ed ↦ π₀.sound (ed.map e.inv))) h

/-- Two vertices of `C ⟶[SSet] D` lie in the same path component iff their functors are
homotopic in `Fun(C, D)`. -/
private theorem pi0_catInfinityHom_eq_iff {C D : SmallQuasicategory.{u + 1}}
    (v w : (C ⟶[SSet.{u + 2}] D) _⦋0⦌) :
    π₀.mk v = π₀.mk w ↔
      AreHomotopic (catInfinity.homVertexEquiv C D v) (catInfinity.homVertexEquiv C D w) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  constructor
  · intro h
    let P : (C ⟶[SSet.{u + 2}] D) _⦋0⦌ → Prop :=
      fun u ↦ AreHomotopic (catInfinity.homVertexEquiv C D v) (catInfinity.homVertexEquiv C D u)
    have hLift : π₀.lift (T := Prop) P (fun a b e ↦ propext
        ⟨fun ha ↦ ha.trans (areHomotopic_of_catInfinityHom_edge e),
         fun hb ↦ hb.trans (areHomotopic_of_catInfinityHom_edge e).symm⟩) (π₀.mk w) =
      π₀.lift (T := Prop) P (fun a b e ↦ propext
        ⟨fun ha ↦ ha.trans (areHomotopic_of_catInfinityHom_edge e),
         fun hb ↦ hb.trans (areHomotopic_of_catInfinityHom_edge e).symm⟩) (π₀.mk v) :=
      congrArg _ h.symm
    exact hLift.mpr (AreHomotopic.refl _)
  · intro hH
    let : (functorSimplicialSet C.1 D.1).Quasicategory := functorSimplicialSet_quasicategory C.1 D.1
    obtain ⟨iso⟩ := hH
    obtain ⟨eF, heF⟩ := exists_edge_of_homotopyCategory_hom iso.hom
    have hIso : IsIso (HomotopyCategory.homMk eF) := heF.symm ▸ inferInstance
    have hMemEdge : eF.edge ∈ (equivalenceCore ((ihom C.1).obj D.1)).obj (op ⦋1⦌) :=
      (edge_mem_equivalenceCore_iff_isIso_homMk eF).2 hIso
    apply pi0_mk_eq_of_iso (catInfinity.homIsoULiftEquivalenceCore C D)
    have hvCore : (catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) v =
        ULift.up ⟨functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D v),
          (homIsoULiftEquivalenceCore_app_zero v) ▸
            ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) v).down.property⟩ :=
      ULift.ext (Subtype.ext (homIsoULiftEquivalenceCore_app_zero v))
    have hwCore : (catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) w =
        ULift.up ⟨functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D w),
          (homIsoULiftEquivalenceCore_app_zero w) ▸
            ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) w).down.property⟩ :=
      ULift.ext (Subtype.ext (homIsoULiftEquivalenceCore_app_zero w))
    rw [hvCore, hwCore]
    exact π₀.sound (Edge.mk (ULift.up ⟨eF.edge, hMemEdge⟩)
      (ULift.ext (Subtype.ext eF.src_eq)) (ULift.ext (Subtype.ext eF.tgt_eq)))

/-- Two vertices `A, B` of `Cat∞` are isomorphic in `Ho(Cat∞)` if and only if there is a
categorical equivalence `A ⟶ B`. -/
private theorem nonempty_iso_catInfinity_iff (A B : SmallQuasicategory.{u + 1}) :
    Nonempty (HomotopyCategory.mk ((catInfinity.vertexEquiv.{u + 1}).symm A) ≅
        HomotopyCategory.mk ((catInfinity.vertexEquiv.{u + 1}).symm B)) ↔
      ∃ f : A.1 ⟶ B.1, categoricalEquivalences f := by
  let : A.1.Quasicategory := A.2
  let : B.1.Quasicategory := B.2
  let C := ForgetEnrichment SSet.{u + 2} SmallQuasicategory.{u + 1}
  let eNerve : catInfinity.{u + 1} ≅ SimplicialNerve C :=
    (simplicialNerveFunctorIso C).symm
  let eHo : catInfinity.{u + 1}.HomotopyCategory ≌ (SimplicialNerve C).HomotopyCategory :=
    Cat.equivOfIso (hoFunctor.mapIso eNerve)
  let F : catInfinity.{u + 1}.HomotopyCategory ⥤ SimplicialComponents.ComponentCategory.{u + 2} C :=
    eHo.functor ⋙ nerveHomotopyCategoryToComponents C
  have hFEquiv : F.IsEquivalence :=
    CategoryTheory.Functor.isEquivalence_trans eHo.functor (nerveHomotopyCategoryToComponents C)
  have hObj (X : SmallQuasicategory.{u + 1}) :
      F.obj (HomotopyCategory.mk ((catInfinity.vertexEquiv.{u + 1}).symm X)) =
        SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} X) := by
    change (nerveHomotopyCategoryToComponents C).obj
      (HomotopyCategory.mk (eNerve.hom.app (op ⦋0⦌) ((catInfinity.vertexEquiv.{u + 1}).symm X))) = _
    rw [nerveHomotopyCategoryToComponents_obj]
    apply congrArg SimplicialComponents.of
    change (((coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}).symm X).obj
      (SimplicialThickening.mk (ULift.up 0))) = X
    exact (coherentNerveVertexEquiv_eval
      ((coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}).symm X)).symm.trans
      ((coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}).apply_symm_apply X)
  have hCompId (X Y : SmallQuasicategory.{u + 1})
      (v : (X ⟶[SSet.{u + 2}] Y) _⦋0⦌) (w : (Y ⟶[SSet.{u + 2}] X) _⦋0⦌) :
      (SimplicialComponents.homMk (x := ForgetEnrichment.of SSet.{u + 2} X)
          (y := ForgetEnrichment.of SSet.{u + 2} Y) v ≫
        SimplicialComponents.homMk (x := ForgetEnrichment.of SSet.{u + 2} Y)
          (y := ForgetEnrichment.of SSet.{u + 2} X) w =
        𝟙 (SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} X))) ↔
      π₀.mk ((eComp SSet.{u + 2} X Y X).app (op ⦋0⦌) (v, w)) =
        π₀.mk ((catInfinity.homVertexEquiv X X).symm (𝟙 X.1)) := by
    have hcomp : (catInfinity.homVertexEquiv X X).symm (𝟙 X.1) =
        SSet.unitHomEquiv _ (eId SSet.{u + 2} X) := by
      rw [← catInfinity.homPointEquiv_id X]; rfl
    rw [hcomp, ← SimplicialComponents.homMk_id (ForgetEnrichment.of SSet.{u + 2} X),
      SimplicialComponents.homMk_comp]
    rfl
  constructor
  · rintro ⟨iso⟩
    let isoC : SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} A) ≅
        SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} B) :=
      (eqToIso (hObj A)).symm ≪≫ F.mapIso iso ≪≫ eqToIso (hObj B)
    obtain ⟨v, hv⟩ := SimplicialComponents.homMk_surjective _ _ isoC.hom
    obtain ⟨w, hw⟩ := SimplicialComponents.homMk_surjective _ _ isoC.inv
    let f : A.1 ⟶ B.1 := catInfinity.homVertexEquiv A B v
    let g : B.1 ⟶ A.1 := catInfinity.homVertexEquiv B A w
    refine ⟨f, (categoricalEquivalences_iff_exists_inverse f).2 ⟨g, ?_, ?_⟩⟩
    · have hfg := (hCompId A B v w).1 (by rw [hv, hw]; exact isoC.hom_inv_id)
      have hvw : (eComp SSet.{u + 2} A B A).app (op ⦋0⦌) (v, w) =
          (catInfinity.homVertexEquiv A A).symm (f ≫ g) := by
        simpa only [f, g, Equiv.symm_apply_apply] using catInfinity.homVertexEquiv_symm_comp f g
      rw [hvw] at hfg
      have hH := (pi0_catInfinityHom_eq_iff _ _).1 hfg
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hH
      exact (areHomotopic_iff_functionSpaceIsoClass_eq (f ≫ g) (𝟙 A.1)).1 hH
    · have hgf := (hCompId B A w v).1 (by rw [hv, hw]; exact isoC.inv_hom_id)
      have hwv : (eComp SSet.{u + 2} B A B).app (op ⦋0⦌) (w, v) =
          (catInfinity.homVertexEquiv B B).symm (g ≫ f) := by
        simpa only [f, g, Equiv.symm_apply_apply] using catInfinity.homVertexEquiv_symm_comp g f
      rw [hwv] at hgf
      have hH := (pi0_catInfinityHom_eq_iff _ _).1 hgf
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hH
      exact (areHomotopic_iff_functionSpaceIsoClass_eq (g ≫ f) (𝟙 B.1)).1 hH
  · rintro ⟨f, hf⟩
    obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
    let v := (catInfinity.homVertexEquiv A B).symm f
    let w := (catInfinity.homVertexEquiv B A).symm g
    let isoC : SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} A) ≅
        SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} B) :=
      { hom := SimplicialComponents.homMk v
        inv := SimplicialComponents.homMk w
        hom_inv_id := (hCompId A B v w).2 (by
          rw [catInfinity.homVertexEquiv_symm_comp f g]
          have hH : AreHomotopic (f ≫ g) (𝟙 A.1) :=
            (areHomotopic_iff_functionSpaceIsoClass_eq (f ≫ g) (𝟙 A.1)).2 hfg
          exact (pi0_catInfinityHom_eq_iff _ _).2 (by simpa only [Equiv.apply_symm_apply] using hH))
        inv_hom_id := (hCompId B A w v).2 (by
          rw [catInfinity.homVertexEquiv_symm_comp g f]
          have hH : AreHomotopic (g ≫ f) (𝟙 B.1) :=
            (areHomotopic_iff_functionSpaceIsoClass_eq (g ≫ f) (𝟙 B.1)).2 hgf
          exact (pi0_catInfinityHom_eq_iff _ _).2 (by simpa only [Equiv.apply_symm_apply] using hH)) }
    exact ⟨F.preimageIso (eqToIso (hObj A) ≪≫ isoC ≪≫ (eqToIso (hObj B)).symm)⟩

/-- **HTT Proposition 5.4.2.15(2)**: an object `X` of `Cat̂_∞` lies in `essImage` for
`θ : Acc_κ ⟶ Cat̂_∞` inside `Ho(Cat̂_∞)` precisely when `X` satisfies both
`IsEssentiallySmallQuasicategory` and `IsIdempotentComplete`. -/
theorem mem_essImage_compactObjectsFunctor_iff (κ : Cardinal.{v}) (hκ : κ.IsRegular)
    (X : SmallQuasicategory.{u + 1}) :
    (SSet.mapHomotopyCategory (compactObjectsFunctor.{u, v} κ hκ)).essImage
        (HomotopyCategory.mk ((catInfinity.vertexEquiv.{u + 1}).symm X)) ↔
      IsEssentiallySmallQuasicategory.{u} X.1 ∧ IsIdempotentComplete X.1 := by
  rw [← exists_categoricalEquivalence_kappaCompactObjects_iff κ hκ X]
  constructor
  · rintro ⟨C₀, ⟨iso⟩⟩
    let C : AccKappaObject.{u, v} κ :=
      coherentNerveVertexEquiv (accKappaSimplicial.{u, v} κ hκ) (HomotopyCategory.objEquiv C₀)
    have hObj : (SSet.mapHomotopyCategory (compactObjectsFunctor.{u, v} κ hκ)).obj C₀ =
        HomotopyCategory.mk ((catInfinity.vertexEquiv.{u + 1}).symm (compactObject κ C)) := by
      have hV : (compactObjectsFunctor.{u, v} κ hκ).app (op ⦋0⦌) (HomotopyCategory.objEquiv C₀) =
          (catInfinity.vertexEquiv.{u + 1}).symm (compactObject κ C) := by
        apply (catInfinity.vertexEquiv.{u + 1}).injective
        rw [Equiv.apply_symm_apply]
        exact coherentNerveVertexEquiv_naturality (compactObjectsFunctorSimplicial.{u, v} κ hκ)
          (HomotopyCategory.objEquiv C₀)
      exact congrArg HomotopyCategory.mk hV
    obtain ⟨e, he⟩ := (nonempty_iso_catInfinity_iff (compactObject κ C) X).1
      ⟨(eqToIso hObj).symm ≪≫ iso⟩
    exact ⟨C, e, he⟩
  · rintro ⟨C, e, he⟩
    let C₀ : (accKappa.{u, v} κ hκ).HomotopyCategory :=
      HomotopyCategory.mk ((coherentNerveVertexEquiv (accKappaSimplicial.{u, v} κ hκ)).symm C)
    have hObj : (SSet.mapHomotopyCategory (compactObjectsFunctor.{u, v} κ hκ)).obj C₀ =
        HomotopyCategory.mk ((catInfinity.vertexEquiv.{u + 1}).symm (compactObject κ C)) := by
      have hV : (compactObjectsFunctor.{u, v} κ hκ).app (op ⦋0⦌)
            ((coherentNerveVertexEquiv (accKappaSimplicial.{u, v} κ hκ)).symm C) =
          (catInfinity.vertexEquiv.{u + 1}).symm (compactObject κ C) := by
        apply (catInfinity.vertexEquiv.{u + 1}).injective
        rw [Equiv.apply_symm_apply]
        have hnat := coherentNerveVertexEquiv_naturality
          (compactObjectsFunctorSimplicial.{u, v} κ hκ)
          ((coherentNerveVertexEquiv (accKappaSimplicial.{u, v} κ hκ)).symm C)
        rw [Equiv.apply_symm_apply] at hnat
        exact hnat
      exact congrArg HomotopyCategory.mk hV
    obtain ⟨iso⟩ := (nonempty_iso_catInfinity_iff (compactObject κ C) X).2 ⟨e, he⟩
    exact ⟨C₀, ⟨eqToIso hObj ≪≫ iso⟩⟩

end

end HigherToposTheory.AccessibleCompactEmbedding
