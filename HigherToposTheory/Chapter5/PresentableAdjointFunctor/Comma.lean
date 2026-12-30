module

public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
public import HigherToposTheory.Chapter5.PresentableRepresentability.AmbientCones
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-!
# Adjunction criteria for presentable quasicategories

The adjunctions are interval correspondences for the original functor, as in
[HTT Corollary 5.5.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=484)
(April 2017, printed p. 466).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (hom_ext)
open LeanFormalizations.Quasicategories (IsFinal IsInitial isInitial_op_of_isFinal rightFibrations leftFibrations
    oppositePointUndercategoryIso oppositePointUndercategoryIso_projection)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

namespace PresentableAdjointFunctor

/-- Composition at possibly different regular cardinals, with a fixed
smallness universe for the shapes of filtered colimits. -/
theorem comp_smallKappaContinuous {C D E : SSet.{v}} {F : C ⟶ D} {G : D ⟶ E}
    {κ τ : Cardinal.{u}} (hF : IsSmallKappaContinuous.{v, u, w} F κ)
    (hG : IsSmallKappaContinuous.{v, u, w} G τ) :
    IsSmallKappaContinuous.{v, u, w} (F ≫ G) (max κ τ) := by
  have hr : (max κ τ).IsRegular := by
    rcases le_total κ τ with h | h
    · simpa only [max_eq_right h] using hG.domain.isRegular
    · simpa only [max_eq_left h] using hF.domain.isRegular
  refine ⟨⟨hF.domain.quasicategory, hr, fun hK d ↦
    hF.domain.exists_colimit (hK.of_le hF.domain.isRegular (le_max_left κ τ)) d⟩,
    hG.codomain, ?_⟩
  intro K _ hK c hc
  exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc c F G)).mp
    (hG.preserves_colimit (hK.of_le hG.domain.isRegular (le_max_right κ τ)) _
      (hF.preserves_colimit (hK.of_le hF.domain.isRegular (le_max_left κ τ)) c hc))

/-- The continuity witnesses for two accessible functors give an accessibility
witness for their literal composite at the same bound on diagram size. -/
theorem exists_smallKappaContinuous_comp {C D E : SSet.{v}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{v, u, w} F κ)
    (hG : ∃ τ : Cardinal.{u}, IsSmallKappaContinuous.{v, u, w} G τ) :
    ∃ ρ : Cardinal.{u}, IsSmallKappaContinuous.{v, u, w} (F ≫ G) ρ := by
  obtain ⟨κ, hκ⟩ := hF
  obtain ⟨τ, hτ⟩ := hG
  exact ⟨max κ τ, comp_smallKappaContinuous hκ hτ⟩

private abbrev I := (Δ[1] : SSet.{v})

open IntervalCorrespondence in
private theorem intervalFace_whisker {C D : SSet.{v}} (f : C ⟶ D) (i : Fin 2) :
    intervalFace C i ≫ (f ▷ I) = f ≫ intervalFace D i := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [intervalFace]

open IntervalCorrespondence in
private theorem intervalEdge_whisker {C D : SSet.{v}} (f : C ⟶ D) (x : C _⦋0⦌) :
    intervalEdge x ≫ (f ▷ I) = intervalEdge (f.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [intervalEdge, SSet.const_comp]

set_option backward.isDefEq.respectTransparency false in
open IntervalCorrespondence in
/-- The same bicartesian interval presents the adjunction after identifying its
two endpoints by simplicial isomorphisms. The displayed maps must commute
with the endpoint isomorphisms. -/
theorem adjunction_of_endpoint_isos {C D C' D' : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}
    (eC : C ≅ C') (eD : D ≅ D') (hF : eC.hom ≫ F' = F ≫ eD.hom)
    (hG : eD.hom ≫ G' = G ≫ eC.hom) (h : IsQuasicategoryLeftAdjoint F' G') :
    IsQuasicategoryLeftAdjoint F G := by
  obtain ⟨M, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  let N : QuasicategoryAdjunction C D :=
    { total := M.total
      projection := M.projection
      source := eC.hom ≫ M.source
      target := eD.hom ≫ M.target
      sourceEquivalence := categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences.of_isIso _) M.sourceEquivalence
      targetEquivalence := categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences.of_isIso _) M.targetEquivalence
      sourceQuasicategory := inferInstance
      targetQuasicategory := inferInstance
      cartesian := M.cartesian
      cocartesian := M.cocartesian }
  have hs : N.toIntervalCorrespondence.sourceInclusion =
      eC.hom ≫ M.toIntervalCorrespondence.sourceInclusion := Category.assoc _ _ _
  have ht : N.toIntervalCorrespondence.targetInclusion =
      eD.hom ≫ M.toIntervalCorrespondence.targetInclusion := Category.assoc _ _ _
  refine ⟨N, ⟨⟨(eC.hom ▷ I) ≫ a.hom, ?_, ?_, ?_⟩, ?_⟩,
    ⟨⟨(eD.hom ▷ I) ≫ b.hom, ?_, ?_, ?_⟩, ?_⟩⟩
  · rw [Category.assoc, a.over, CartesianMonoidalCategory.whiskerRight_snd]
  · rw [← Category.assoc, intervalFace_whisker, Category.assoc, a.atSource, hs]
  · rw [← Category.assoc, intervalFace_whisker, Category.assoc, a.atTarget,
      ← Category.assoc, hF, Category.assoc, ht]
  · intro x
    rw [← Category.assoc, intervalEdge_whisker]
    exact ha _
  · rw [Category.assoc, b.over, CartesianMonoidalCategory.whiskerRight_snd]
  · rw [← Category.assoc, intervalFace_whisker, Category.assoc, b.atSource,
      ← Category.assoc, hG, Category.assoc, hs]
  · rw [← Category.assoc, intervalFace_whisker, Category.assoc, b.atTarget, ht]
  · intro y
    rw [← Category.assoc, intervalEdge_whisker]
    exact hb _

/-- A right adjoint to the literal simplicial opposite supplies a left
adjoint to the original functor. -/
theorem exists_leftAdjoint_iff_exists_rightAdjoint_op {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) :
    (∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint G F) ↔
      ∃ H : D.op ⟶ C.op, IsQuasicategoryLeftAdjoint (opFunctor.map F) H := by
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨opFunctor.map G, hG.op⟩
  · rintro ⟨H, hH⟩
    let e := SSet.opFunctorCompOpFunctorIso.{v}
    refine ⟨(e.app D).inv ≫ opFunctor.map H ≫ (e.app C).hom,
      adjunction_of_endpoint_isos (e.app D).symm (e.app C).symm ?_ ?_ hH.op⟩
    · simp [Category.assoc]
    · exact e.inv.naturality F

set_option backward.isDefEq.respectTransparency false in
/-- A colimit-preserving original functor acts on opposite diagrams by a
limit-preserving functor at the same size bound. -/
theorem preservesSmallLimits_op_of_preservesSmallColimits {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F) :
    PreservesSmallLimits.{u} (opFunctor.map F) := by
  let e := SSet.opFunctorCompOpFunctorIso.{v}
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op (X := C.op)
  let : D.op.op.Quasicategory := quasicategory_op (X := D.op)
  let eC : C.op.op ≅ C := e.app C
  let eD : D.op.op ≅ D := e.app D
  intro K _ q hq
  let : FunctorToTypes.Small.{u} K.op :=
    fun n ↦ small_of_injective (SSet.opObjEquiv (X := K) (n := n)).injective
  have hqOp := (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq
  have h₁ := (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso eC.hom) (oppositeLimitConeDiagram q)).2 hqOp
  have h₂ := hF _ h₁
  have h₃ : IsColimitDiagram ((oppositeLimitConeDiagram q ≫
      opFunctor.map (opFunctor.map F)) ≫ eD.hom) := by
    have hnat : opFunctor.map (opFunctor.map F) ≫ eD.hom = eC.hom ≫ F :=
      e.hom.naturality F
    rw [Category.assoc, hnat, ← Category.assoc]
    exact h₂
  apply (isLimitDiagram_iff_isColimitDiagram_opposite _).2
  rw [show oppositeLimitConeDiagram (q ≫ opFunctor.map F) =
      oppositeLimitConeDiagram q ≫ opFunctor.map (opFunctor.map F) by
        rw [oppositeLimitConeDiagram, opFunctor.map_comp, ← Category.assoc]
        rfl]
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso eD.hom) _).1 h₃

/-- The dual of HTT 5.2.4.2 on arbitrary pullback squares along the original
functor, expressed by initial vertices in the actual total spaces. -/
theorem exists_leftAdjoint_iff_pullback_hasInitial {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) :
    (∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint G F) ↔
      ∀ ⦃E' E : SSet.{v}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ C⦄ ⦃p : E ⟶ D⦄,
        IsPullback t p' p F → IsLeftFibration p → (∃ x : E _⦋0⦌, IsInitial E x) →
          ∃ x : E' _⦋0⦌, IsInitial E' x := by
  let O := SSet.opFunctor.{v}
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  rw [exists_leftAdjoint_iff_exists_rightAdjoint_op, exists_rightAdjoint_iff_pullback_preservesRepresentability]
  constructor
  · intro h E' E t p' p sq hp hx
    have hpOp : IsRepresentableRightFibration (O.map p) :=
      ⟨(isLeftFibration_iff_op_isRightFibration p).1 hp, by
        obtain ⟨x, hx⟩ := hx
        exact ⟨opObjEquiv.symm x, (isInitial_iff_isFinal_op x).1 hx⟩⟩
    obtain ⟨_, x, hx⟩ := h (O.map_isPullback sq) hpOp
    exact ⟨opObjEquiv x, (isInitial_iff_isFinal_op (opObjEquiv x)).2 (by simpa using hx)⟩
  · intro h E' E t p' p sq hp
    let e := SSet.opFunctorCompOpFunctorIso.{v}
    let p₁ := O.map p ≫ (e.app D).hom
    let p₁' := O.map p' ≫ (e.app C).hom
    have sq₁ : IsPullback (O.map t) p₁' p₁ F :=
      (O.map_isPullback sq).paste_vert
        (IsPullback.of_vert_isIso ⟨e.hom.naturality F⟩)
    have hp₁ : IsLeftFibration p₁ := by
      rw [isLeftFibration_iff_leftFibrations]
      let a : Arrow.mk (O.map p) ≅ Arrow.mk p₁ :=
        Arrow.isoMk (Iso.refl _) (e.app D) (Category.id_comp _).symm
      exact (leftFibrations.arrow_mk_iso_iff a).1
        ((isLeftFibration_iff_leftFibrations _).1 ((isRightFibration_iff_op_isLeftFibration p).1 hp.1))
    obtain ⟨x, hx⟩ := hp.2
    obtain ⟨y, hy⟩ := h sq₁ hp₁ ⟨opObjEquiv.symm x, isInitial_op_of_isFinal hx⟩
    refine ⟨(isRightFibration_iff_rightFibrations _).2
      (rightFibrations.of_isPullback sq ((isRightFibration_iff_rightFibrations _).1 hp.1)), ?_⟩
    have hy' := ((isInitial_iff_isFinal_op y).1 hy).map_iso (e.app E')
    exact ⟨_, hy'⟩

/-- It suffices to find a final vertex in the pullback of each actual point
overcategory along the original functor. -/
theorem exists_rightAdjoint_iff_pointOvercategory_final {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) :
    (∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ↔
      ∀ y : D _⦋0⦌, ∃ x : (pullback (simplicialOvercategoryProjection
        (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D)) F) _⦋0⦌, IsFinal _ x := by
  rw [exists_rightAdjoint_iff_pullback_preservesRepresentability,
    preservesRepresentableRightFibrations_iff_pointOvercategories]
  apply forall_congr'
  intro y
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact (isRightFibration_iff_rightFibrations _).2
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection _)))

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to find an initial vertex in the pullback of each actual point
undercategory along the original functor. The opposite comparison commutes
with the maps to the original bases. -/
theorem exists_leftAdjoint_iff_pointUndercategory_initial {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) :
    (∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint G F) ↔
      ∀ y : D _⦋0⦌, ∃ x : (pullback (simplicialUndercategoryProjection
        (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D)) F) _⦋0⦌, IsInitial _ x := by
  let O := SSet.opFunctor.{v}
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  rw [exists_leftAdjoint_iff_exists_rightAdjoint_op, exists_rightAdjoint_iff_pointOvercategory_final]
  have h (y : D _⦋0⦌) :
      (∃ x : (pullback (simplicialOvercategoryProjection
        (SSet.const (opObjEquiv.symm y) : (Δ[0] : SSet.{v}) ⟶ D.op)) (O.map F)) _⦋0⦌,
        IsFinal _ x) ↔
      ∃ x : (pullback (simplicialUndercategoryProjection
        (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D)) F) _⦋0⦌, IsInitial _ x := by
    let p := (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D)
    let pOp := (SSet.const (opObjEquiv.symm y) : (Δ[0] : SSet.{v}) ⟶ D.op)
    let a := O.mapIso (simplicialUndercategoryIsoShared p) ≪≫
      oppositePointUndercategoryIso y ≪≫ (simplicialOvercategoryIsoShared pOp).symm
    have ha : a.hom ≫ simplicialOvercategoryProjection pOp =
        O.map (simplicialUndercategoryProjection p) := by
      rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
        ← simplicialOvercategoryIsoShared_projection pOp, Iso.symm_hom, Iso.inv_hom_id_assoc,
        oppositePointUndercategoryIso_projection, Functor.mapIso_hom, ← Functor.map_comp,
        simplicialUndercategoryIsoShared_projection]
    let sq := O.map_isPullback (IsPullback.of_hasPullback (simplicialUndercategoryProjection p) F)
    have sq' : IsPullback (O.map (pullback.fst (simplicialUndercategoryProjection p) F) ≫ a.hom)
        (O.map (pullback.snd (simplicialUndercategoryProjection p) F))
        (simplicialOvercategoryProjection pOp) (O.map F) := by
      have hw : O.map F ≫ 𝟙 D.op = O.map F := Category.comp_id _
      exact hw ▸ sq.paste_horiz
        (IsPullback.of_horiz_isIso (g := 𝟙 D.op) ⟨by rw [ha, Category.comp_id]⟩)
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨opObjEquiv (sq'.isoPullback.inv.app (op ⦋0⦌) x), ?_⟩
      exact IsFinal.map_iso hx sq'.isoPullback.symm
    · rintro ⟨x, hx⟩
      exact ⟨_, IsFinal.map_iso ((isInitial_iff_isFinal_op x).1 hx) sq'.isoPullback⟩
  exact ⟨fun H y ↦ (h y).1 (H (opObjEquiv.symm y)),
    fun H y ↦ (h (opObjEquiv y)).2 (H (opObjEquiv y))⟩

section Classification

variable {C D E P U Ω : SSet.{v}} {F : C ⟶ D} {p : E ⟶ D} {q : P ⟶ C}
  {t : P ⟶ E} {π : U ⟶ Ω} {b : D ⟶ Ω}

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the given comparison to the original pullback square. The target
is the literal classifying pullback of the composite label. -/
noncomputable def restrictClassifyingComparison (sq : IsPullback t q p F)
    (m : Over.mk p ⟶ Over.mk (pullback.snd π b)) :
    Over.mk q ⟶ Over.mk (pullback.snd π (F ≫ b)) :=
  (Over.isoMk sq.isoPullback sq.isoPullback_hom_snd).hom ≫ (Over.pullback F).map m ≫
    ((Over.pullbackComp F b).app (Over.mk π)).inv

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a categorical equivalence between the original fibration and
its classifier along the given functor preserves the comparison. -/
theorem categoricalEquivalence_restrictClassifyingComparison [C.Quasicategory] [D.Quasicategory]
    (sq : IsPullback t q p F) (m : Over.mk p ⟶ Over.mk (pullback.snd π b))
    (hp : quasicategoryIsofibrations p) (hπ : quasicategoryIsofibrations (pullback.snd π b))
    (hm : SimplicialMap.IsCategoricalEquivalence m.left) :
    SimplicialMap.IsCategoricalEquivalence (restrictClassifyingComparison sq m).left := by
  let qπ := pullback.snd π b
  let m' := (Over.pullback F).map m
  have h' : categoricalEquivalences m'.left := by
    apply categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback p F).flip
      (IsPullback.of_hasPullback qπ F).flip hp hπ
      (r := 𝟙 C) (p := 𝟙 D) (q := m.left)
    · simp
    · rw [Category.comp_id]
      exact m.w.symm
    · exact categoricalEquivalences.id_mem C
    · exact categoricalEquivalences.id_mem D
    · exact hm.categoricalEquivalences
    · change pullback.lift (pullback.fst p F ≫ m.left) (pullback.snd p F) _ ≫
        pullback.snd qπ F = pullback.snd p F ≫ 𝟙 C
      rw [pullback.lift_snd, Category.comp_id]
    · exact pullback.lift_fst _ _ _
  let i : Over.mk q ≅ (Over.pullback F).obj (Over.mk p) :=
    Over.isoMk sq.isoPullback sq.isoPullback_hom_snd
  let j := (Over.pullbackComp F b).app (Over.mk π)
  let : IsIso i.hom.left := ((Over.forget C).mapIso i).isIso_hom
  let : IsIso j.inv.left := ((Over.forget C).mapIso j).isIso_inv
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  change categoricalEquivalences (i.hom.left ≫ m'.left ≫ j.inv.left)
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ h' (categoricalEquivalences.of_isIso _))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_final_iff_of_classifyingEquivalence {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y}
    (hf : SimplicialMap.IsCategoricalEquivalence f) :
    (∃ x : X _⦋0⦌, IsFinal X x) ↔ ∃ y : Y _⦋0⦌, IsFinal Y y := by
  let := hf.isEquivalence_mapHomotopyCategory
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hf x).2
        ((SimplicialMap.isHFinal_iff_isFinal x).2 hx))⟩
  · rintro ⟨y, hy⟩
    obtain ⟨a, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory f) (HomotopyCategory.mk y)
    induction a using HomotopyCategory.rec with
    | mk x =>
      refine ⟨x, (SimplicialMap.isHFinal_iff_isFinal x).1
        ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hf x).1 ?_)⟩
      exact (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso i).2
        ((SimplicialMap.isHFinal_iff_isFinal y).2 hy)

private theorem exists_initial_iff_of_classifyingEquivalence {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y}
    (hf : SimplicialMap.IsCategoricalEquivalence f) :
    (∃ x : X _⦋0⦌, IsInitial X x) ↔ ∃ y : Y _⦋0⦌, IsInitial Y y := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  have hOp : SimplicialMap.IsCategoricalEquivalence (opFunctor.map f) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      ((categoricalEquivalences_op_iff _).2 hf.categoricalEquivalences)
  exact (opObjEquiv.symm.exists_congr (fun x ↦ isInitial_iff_isFinal_op x)).trans
    ((exists_final_iff_of_classifyingEquivalence hOp).trans
      (opObjEquiv.symm.exists_congr (fun y ↦ isInitial_iff_isFinal_op y)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- A final vertex of the literal restricted classifier yields a final vertex
of the original total space of the right-fibration pullback. -/
theorem exists_final_iff_of_rightFibrationPullbackClassifier [C.Quasicategory] [D.Quasicategory]
    (sq : IsPullback t q p F) (m : Over.mk p ⟶ Over.mk (pullback.snd π b))
    (hp : IsRightFibration p) (hπ : IsRightFibration π)
    (hm : SimplicialMap.IsCategoricalEquivalence m.left) :
    (∃ x : P _⦋0⦌, IsFinal P x) ↔
      ∃ x : (pullback π (F ≫ b)) _⦋0⦌, IsFinal _ x := by
  have hp' := quasicategoryIsofibrations_of_isRightFibration hp
  have hπ' := quasicategoryIsofibrations_of_isRightFibration hπ
  let : P.Quasicategory := (quasicategory_and_isofibration_of_isPullback sq hp').1
  let : (pullback π (F ≫ b)).Quasicategory :=
    (quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback π (F ≫ b)) hπ').1
  have hb := isRightFibration_iff_rightFibrations (pullback.snd π b)
  have hπb := hb.2 (rightFibrations.of_isPullback (IsPullback.of_hasPullback π b)
    ((isRightFibration_iff_rightFibrations π).1 hπ))
  exact exists_final_iff_of_classifyingEquivalence (categoricalEquivalence_restrictClassifyingComparison
    sq m hp' (quasicategoryIsofibrations_of_isRightFibration hπb) hm)

set_option backward.isDefEq.respectTransparency false in
/-- An initial vertex of the literal restricted classifier yields an initial
vertex of the original total space of the left-fibration pullback. -/
theorem exists_initial_iff_of_leftFibrationPullbackClassifier [C.Quasicategory] [D.Quasicategory]
    (sq : IsPullback t q p F) (m : Over.mk p ⟶ Over.mk (pullback.snd π b))
    (hp : IsLeftFibration p) (hπ : IsLeftFibration π)
    (hm : SimplicialMap.IsCategoricalEquivalence m.left) :
    (∃ x : P _⦋0⦌, IsInitial P x) ↔
      ∃ x : (pullback π (F ≫ b)) _⦋0⦌, IsInitial _ x := by
  have hp' := quasicategoryIsofibrations_of_isLeftFibration hp
  have hπ' := quasicategoryIsofibrations_of_isLeftFibration hπ
  let : P.Quasicategory := (quasicategory_and_isofibration_of_isPullback sq hp').1
  let : (pullback π (F ≫ b)).Quasicategory :=
    (quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback π (F ≫ b)) hπ').1
  have hπb := (isLeftFibration_iff_leftFibrations _).2
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback π b) ((isLeftFibration_iff_leftFibrations π).1 hπ))
  exact exists_initial_iff_of_classifyingEquivalence (categoricalEquivalence_restrictClassifyingComparison
    sq m hp' (quasicategoryIsofibrations_of_isLeftFibration hπb) hm)

end Classification

end PresentableAdjointFunctor

end HigherToposTheory
