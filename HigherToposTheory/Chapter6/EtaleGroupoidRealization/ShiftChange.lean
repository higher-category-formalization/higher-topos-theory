module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ZeroLeg
import all HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter7.LeftAdjointableSquares
import HigherToposTheory.Chapter1.IntervalEndomorphisms

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial
universe u v
namespace HigherToposTheory.ShiftSection
open PointwiseKanExtension BicartesianDualClassification
noncomputable section

/-! HTT 6.3.5.13 (b″), p. 625. The terminal shift and the orientation of its
mate follow Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
We retain the given square when transporting between the two row fibrations. -/

section
open MarkedSSet

-- Use the initial-vertex lifting argument of CovariantMappingSimplexApproximation
-- with the prescribed top edge as parameter inclusion and time first.
private theorem liftProperty {E K : SSet.{v}} {p : E ⟶ Base}
    (hp : IsCocartesianFibration p) (i : Δ[1] ⟶ K) [Mono i] :
    HasLiftingProperty
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{v})
        (markedInitialVertex 1) (flat.map i)).ι (naturalCocartesianHom p hp) := by
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{v})
    (markedInitialVertex 1) (flat.map i)
  let Q := oppositePushoutProduct P
  let F := oppositeFunctor.{v}
  let : F.IsEquivalence := oppositeEquivalence.isEquivalence_functor
  let : SSet.opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hi : cofibrations (F.map (flat.map i)) := (cofibrations_iff _).2
    (show Mono (SSet.opFunctor.map i) by infer_instance)
  have hQ : markedAnodyne Q.ι :=
    (markedAnodyne_pushoutProduct_iff Q).1
      (markedAnodyne_pushoutProduct (markedAnodyne_opposite_markedInitialVertex 1) hi)
  let a := prodComparisonIso F (sharp.obj (Δ[1] : SSet.{v})) (flat.obj K)
  apply hasLiftingProperty_naturalCocartesianHom_of_markedAnodyne_opposite hp
  have h := markedAnodyne.comp_mem _ _ hQ (markedAnodyne.of_isIso a.inv)
  change markedAnodyne ((F.map P.ι ≫ a.hom) ≫ a.inv) at h
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h

set_option backward.isDefEq.respectTransparency false in
private theorem extendSquare {E K : SSet.{v}} {p : E ⟶ Base}
    (hp : IsCocartesianFibration p) (i : Δ[1] ⟶ K) [Mono i]
    (a : K ⟶ E) (b : Δ[1] ⊗ K ⟶ Base)
    (ha : a ≫ p = leftCylinderEndpoint 0 K ≫ b)
    (L : Δ[1] ⊗ Δ[1] ⟶ E)
    (hL : L ≫ p = Δ[1] ◁ i ≫ b)
    (h₀ : leftCylinderEndpoint 0 Δ[1] ≫ L = i ≫ a)
    (hv : ∀ x : (Δ[1] : SSet.{v}) _⦋0⦌,
      IsCocartesianEdge p (lift (𝟙 Δ[1]) (SSet.const x) ≫ L)) :
    ∃ H : Δ[1] ⊗ K ⟶ E, H ≫ p = b ∧ leftCylinderEndpoint 0 K ≫ H = a ∧
      Δ[1] ◁ i ≫ H = L ∧ ∀ x : K _⦋0⦌,
        IsCocartesianEdge p (lift (𝟙 Δ[1]) (SSet.const x) ≫ H) := by
  let A := flat.obj (Δ[0] : SSet.{v})
  let B := sharp.obj (Δ[1] : SSet.{v})
  let D := flat.obj (Δ[1] : SSet.{v})
  let Z := flat.obj K
  let j : A ⟶ B := markedInitialVertex 1
  let V := naturalCocartesian p hp
  let s : B ⊗ D ⟶ V := ⟨L, by
    intro e he
    obtain ⟨x, hx⟩ := ((mem_tensorObj_marked_iff B D e).1 he).2
    let w := e ≫ fst B.obj D.obj
    have hw : e = w ≫ lift (𝟙 Δ[1]) (SSet.const x) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, SSet.comp_const]
        exact hx.symm
    change (e ≫ L) ∈ V.marked
    rw [hw, Category.assoc]
    rcases stdSimplex_one_edge_eq_id_or_const w with h | ⟨k, h⟩
    · rw [h, Category.id_comp]
      exact hv x
    · rw [h, SSet.const_comp]
      exact V.const_mem _⟩
  let t : A ⊗ Z ⟶ V := snd A Z ≫ (flatHomEquiv K V).symm a
  have hj (T : SSet.{v}) : j.hom ▷ T = snd Δ[0] T ≫ leftCylinderEndpoint 0 T := by
    have hj₀ : j.hom = stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro x
      fin_cases x
      rfl
    rw [hj₀]
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerRight_fst, stdSimplex.δ_one_eq_const, SSet.comp_const,
        Category.assoc, leftCylinderEndpoint, lift_fst, SSet.comp_const]
    · rw [whiskerRight_snd, Category.assoc, leftCylinderEndpoint, lift_snd, Category.comp_id]
  have overlap : (j ▷ D) ≫ s = (A ◁ flat.map i) ≫ t := by
    apply MarkedSSet.hom_ext
    change (j.hom ▷ Δ[1]) ≫ L = (Δ[0] ◁ i) ≫ snd _ _ ≫ a
    rw [hj, Category.assoc, h₀, whiskerLeft_snd_assoc]
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{v}) j (flat.map i)
  let glued := P.isPushout.desc s t overlap
  let base : B ⊗ Z ⟶ sharp.obj Base := (sharpHomEquiv _ _).symm b
  have sq : CommSq glued P.ι (naturalCocartesianHom p hp) base := by
    constructor
    apply P.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, ← Category.assoc, P.inl_ι]
      exact MarkedSSet.hom_ext hL
    · rw [← Category.assoc, P.isPushout.inr_desc, ← Category.assoc, P.inr_ι]
      apply MarkedSSet.hom_ext
      change (snd Δ[0] K ≫ a) ≫ p = (j.hom ▷ K) ≫ b
      rw [hj, Category.assoc, ha, Category.assoc]
  obtain ⟨l⟩ := ((liftProperty hp i).sq_hasLift sq).exists_lift
  refine ⟨l.l.hom, congrArg MarkedSSet.Hom.hom l.fac_right, ?_, ?_, fun x ↦
    l.l.map_mem ((mem_tensorObj_marked_iff B Z _).2 ⟨trivial, ⟨x, (lift_snd _ _).symm⟩⟩)⟩
  · have ht := congrArg MarkedSSet.Hom.hom (show P.inr ≫ P.ι ≫ l.l = t by
      rw [l.fac_left, P.isPushout.inr_desc])
    rw [← Category.assoc, P.inr_ι] at ht
    change (j.hom ▷ K) ≫ l.l.hom = snd Δ[0] K ≫ a at ht
    rw [hj, Category.assoc] at ht
    have hr := congrArg (lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫ ·) ht
    simpa only [lift_snd_assoc, Category.id_comp] using hr
  · have hs : P.inl ≫ P.ι ≫ l.l = s := by rw [l.fac_left, P.isPushout.inl_desc]
    rw [← Category.assoc, P.inl_ι] at hs
    exact congrArg MarkedSSet.Hom.hom hs
end

variable {E : SSet.{v}} (p : E ⟶ Base) (e : Δ[1] ⟶ Base.{v})

private abbrev square := Δ[1] ◁ e ≫ β₀
private abbrev row (k : Fin 2) := leftCylinderEndpoint k Δ[1] ≫ square e
private abbrev top := pullback p (row e 0)
private abbrev proj := pullback.snd p (row e 0)
private abbrev cylinder := (Δ[1] ◁ proj p e) ≫ square e

private theorem restrictTime (k : Fin 2) :
    leftCylinderEndpoint k (top p e) ≫ cylinder p e = proj p e ≫ row e k := by
  unfold cylinder row
  rw [← Category.assoc, ← Category.assoc (proj p e)]
  congr 1

private def transport (H : Δ[1] ⊗ top p e ⟶ E) (h : H ≫ p = cylinder p e) :
    top p e ⟶ pullback p (row e 1) :=
  pullback.lift (leftCylinderEndpoint 1 _ ≫ H) (proj p e)
    (by rw [Category.assoc, h, restrictTime])

private theorem transport_proj (H : Δ[1] ⊗ top p e ⟶ E) (h : H ≫ p = cylinder p e) :
    transport p e H h ≫ pullback.snd p (row e 1) = proj p e :=
  pullback.lift_snd _ _ _

/-- Invertibility for the comparison induced by this very map of correspondences.
The fiber maps are the two vertical transports and the associated right functors
are the horizontal Cartesian transports. -/
private def InvertibleMate {M' M : SSet.{v}} (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f)) : Prop :=
  ∃ (q : correspondenceFiber f 1 ⟶ correspondenceFiber f 0)
    (q' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0)
    (hq : (strictIntervalCorrespondence f).IsAssociatedRight q)
    (hq' : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight q'),
    IsIso (correspondenceMate P f hf hf' hq hq')

private def ShiftMate (hp : IsCartesianFibration p) : Prop :=
  ∀ (H : Δ[1] ⊗ top p e ⟶ E) (h : H ≫ p = cylinder p e),
    leftCylinderEndpoint 0 _ ≫ H = pullback.fst p (row e 0) →
    (∀ x : (top p e) _⦋0⦌, IsCocartesianEdge p (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)) →
    InvertibleMate (transport p e H h) (pullback.snd p (row e 1))
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp)
      (by rw [transport_proj]; exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp)

/-- Relative extension keeps both rows of L fixed. Restrict the mate criterion
back along its top edge, a section of the first row pullback. -/
private theorem baseChange_of_shiftMate (hp : IsBicartesianFibration p)
    (hm : ShiftMate p e hp.1) : BaseChange p e := by
  intro L hL ht hv
  let i : Δ[1] ⟶ top p e := pullback.lift (leftCylinderEndpoint 0 _ ≫ L) (𝟙 _)
    (by rw [Category.assoc, hL, Category.id_comp])
  have hi : i ≫ proj p e = 𝟙 _ := pullback.lift_snd _ _ _
  have : Mono i := mono_of_mono_fac hi
  have hi₀ : i ≫ pullback.fst p (row e 0) = leftCylinderEndpoint 0 _ ≫ L :=
    pullback.lift_fst _ _ _
  obtain ⟨H, h, h₀, hfix, hc⟩ := extendSquare hp.2 i (pullback.fst p (row e 0))
    (cylinder p e) (by rw [restrictTime]; exact pullback.condition)
    L (by rw [hL, cylinder, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hi,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]) hi₀.symm hv
  obtain ⟨q, q', hq, hq', iso⟩ := hm H h h₀ hc
  have hiCart : IsCartesianEdge (proj p e) i :=
    (hp.1.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p (row e 0)) i).2
      (by rw [hi₀]; exact ht)
  have hb := (isIso_correspondenceMate_iff_preservesCartesian _ _ _ _ hq hq').1 iso i
    (by rw [transport_proj]; exact hiCart)
  have hrow := (hp.1.isCartesianEdge_iff_of_isPullback
    (IsPullback.of_hasPullback p (row e 1)) _).1 hb
  have hbottom : i ≫ leftCylinderEndpoint 1 (top p e) =
      leftCylinderEndpoint 1 Δ[1] ≫ (Δ[1] ◁ i) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  rw [Category.assoc, transport, pullback.lift_fst, ← Category.assoc, hbottom,
    Category.assoc, hfix] at hrow
  exact hrow

private theorem rightTransport {M : SSet.{v}} (f : M ⟶ Δ[1]) (hf : IsCartesianFibration f) :
    ∃ q, (strictIntervalCorrespondence f).IsAssociatedRight q := by
  let : InnerFibration f := hf.innerFibration
  let : (correspondenceFiber f 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd f
      (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)))
  exact (strictIntervalCorrespondence f).exists_isAssociatedRight hf

private abbrev inverseImages (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) :
    Base.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1} :=
  X ≫ rTopEt.{u}.ι ≫ rTopToLTopOp ≫ LTop.op.ι ≫ catInfinity.oppositeIso.hom

/-- The missing geometric comparison, restricted to the terminal shift.
Use the pullback of the given square, with its commutativity data. -/
private def EtaleShiftComparison (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q) : Prop :=
  IsCartesianClassifiedBy q (inverseImages X) →
  ∀ e : Δ[1] ⟶ Base.{u + 2},
    IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))) →
    ∀ (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e),
      leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0) →
      (∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)) →
      let P := transport q e H h
      let f := pullback.snd q (row e 1)
      let hf : IsCartesianFibration f :=
        isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
      let hf' : IsCartesianFibration (P ≫ f) := by
        unfold P f
        rw [transport_proj]
        exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
      IsIso (correspondenceMate P f hf hf' (rightTransport f hf).choose_spec
        (rightTransport (P ≫ f) hf').choose_spec)

private theorem groupoidShift_of_mate
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    {E : SSet.{u + 2}} (p : E ⟶ Base) (hp : IsBicartesianFibration p)
    (one : {s : (cartesianSections p : SSet.{u + 2}) _⦋0⦌ //
      IsFinal (cartesianSections p : SSet.{u + 2}) s})
    (hclass : IsCartesianClassifiedBy p (inverseImages X))
    (hm : EtaleShiftComparison X p hp) :
    let F := X ≫ rTopEt.{u}.ι
    let A := SimplicialObjectIn.terminalShift F
    IsGeometricRealization (shift ≫ F) A ∧
      A.augmentationVertex = SimplicialObjectIn.degree F 0 ∧
      Subcomplex.range A ≤ rTopEt.{u} ∧
      ∃ (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ E)
        (U : (cartesianSections p : SSet.{u + 2}) _⦋0⦌),
        leftCylinderEndpoint 0 Base ≫ β = shift ≫ sectionMap p one.val ∧
        β ≫ p = β₀ ∧ Vertical p β ∧ leftCylinderEndpoint 1 Base ≫ β = sectionMap p U ∧
        curry ((β ≫ p) ≫ F) = SimplicialObjectIn.terminalShiftTransformation F := by
  apply groupoidShift X hX p hp one
  intro e he
  apply baseChange_of_shiftMate p e hp
  intro H h h₀ hv
  exact ⟨_, _, _, _, hm hclass e he H h h₀ hv⟩

end
end HigherToposTheory.ShiftSection
