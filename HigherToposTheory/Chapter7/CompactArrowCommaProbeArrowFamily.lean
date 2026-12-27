module

public import HigherToposTheory.Chapter7.CompactArrowCommaProbeComparison
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter7.CompactArrowCommaProbeComparison
import all HigherToposTheory.Chapter7.CompactArrowCommaTargetChart
import all HigherToposTheory.Chapter7.CompactArrowPointComma
import all HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter4.PointedYonedaTransport
import all HigherToposTheory.Chapter6.NTopoi
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter4.DiagramExistenceTransport
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.AdjointFunctorCategories.RelativeOuterHorn
import all HigherToposTheory.Chapter7.PullbackSquareFibres
import all LeanFormalizations.Quasicategories.LastOuterHornFilling

/-!
# The fixed-target family of compact probe arrows

A vertical mate with the actual endpoint coordinates defines a map of
families over the probe slice.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SliceClassification (sliceProj sliceOver sliceOne)
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

/-- A vertical arrow cylinder over a fixed target and with the specified
endpoints defines a map into the strict family of arrows to the terminal
endpoint. This recovers both the probe projection and the underlying arrow. -/
theorem exists_probeArrowMap_of_fixedTargetCylinder
    {D K C B : SSet.{v}} (p : C ⟶ B) (b : B _⦋0⦌)
    (q : D ⟶ K) (m : D ⊗ (Δ[1] : SSet.{v}) ⟶ C) (hm : m ≫ p = SSet.const b) :
    let c₀ := SSet.const (X := (Δ[0] : SSet.{v})) b
    let V := pullback p c₀
    ∀ (a : K ⟶ V) (c : V _⦋0⦌)
      (_ : SSet.ι₀ ≫ m = q ≫ a ≫ pullback.fst p c₀)
      (_ : SSet.ι₁ ≫ m = SSet.const (X := D) c ≫ pullback.fst p c₀),
      let c₁ := SSet.const (X := (Δ[0] : SSet.{v})) c
      let s := fixedTargetSource c₁
      ∃ u : D ⟶ pullback s a,
        u ≫ pullback.snd s a = q ∧
        u ≫ pullback.fst s a ≫ pullback.fst (arrowEndpoint V 1) c₁ ≫
          (ihom (Δ[1] : SSet.{v})).map (pullback.fst p c₀) = horizontalArrowDiagram m := by
  intro c₀ V a c ha hc c₁ s
  let I := (Δ[1] : SSet.{v})
  let n : D ⊗ I ⟶ V := pullback.lift m (stdSimplex.isTerminalObj₀.from _) (by rw [hm, SSet.comp_const])
  have hn : n ≫ pullback.fst p c₀ = m := pullback.lift_fst _ _ _
  have hn₀ : SSet.ι₀ ≫ n = q ≫ a := by
    apply pullback.hom_ext
    · rw [Category.assoc, hn, ha, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hn₁ : SSet.ι₁ ≫ n = SSet.const c := by
    apply pullback.hom_ext
    · rw [Category.assoc, hn, hc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let e : D ⟶ fixedTargetArrowFiber c₁ := pullback.lift (horizontalArrowDiagram n)
    (stdSimplex.isTerminalObj₀.from D) (by
      rw [horizontalArrowDiagram_endpoint_one, hn₁, SSet.comp_const])
  have he : e ≫ pullback.fst (arrowEndpoint V 1) c₁ = horizontalArrowDiagram n := pullback.lift_fst _ _ _
  have hs : e ≫ s = q ≫ a := by
    change e ≫ pullback.fst (arrowEndpoint V 1) c₁ ≫ arrowEndpoint V 0 = _
    rw [← Category.assoc, he, horizontalArrowDiagram_endpoint_zero, hn₀]
  let u : D ⟶ pullback s a := pullback.lift e q hs
  refine ⟨u, pullback.lift_snd _ _ _, ?_⟩
  have hu : u ≫ pullback.fst s a = e := pullback.lift_fst _ _ _
  rw [← Category.assoc u, hu, ← Category.assoc e, he]
  apply uncurry_injective
  rw [uncurry_natural_right]
  simp only [horizontalArrowDiagram, uncurry_curry, Category.assoc, hn]

/-- The actual compact relative diagram has a coherent map over the probe
slice to arrows from its chosen canonical product source to its original
terminal target. The terminal target is read in the native join slice. -/
theorem exists_compactProbeArrowFamilyMap
    {Y D : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    {F W : Y _⦋0⦌} (r : Y ⟶ sliceOver F)
    (J : compactArrowPointComma Y F ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hJ : J ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = compactArrowPointCommaBase Y F)
    (hCart : ∀ e : (Δ[1] : SSet.{v + 1}) ⟶ compactArrowPointComma Y F,
      IsCartesianEdge (compactArrowPointCommaBase Y F) e →
        IsCartesianEdge (pullback.snd (arrowEndpoint (sliceOver F) 1) r) (e ≫ J))
    (s t : Over.mk (sliceProj W) ⟶ Over.mk (compactArrowCommaCoreBase F))
    (q : D ⟶ sliceOver W) (d : D ⟶ leftFibrationCotensor (compactArrowPointCommaBase Y F) Δ[1]) :
    let K := sliceOver W
    let T := (r ≫ sliceProj F).app (op ⦋0⦌) W
    let b₀ := SSet.const (X := (Δ[0] : SSet.{v + 1})) T
    let I := (Δ[1] : SSet.{v + 1})
    let p := arrowEndpoint Y 1
    let C := (ihom I).obj Y
    let V := fixedTargetArrowFiber b₀
    let E := compactArrowPointComma Y F
    let p₀ := compactArrowPointCommaBase Y F
    let i := (cartesianEdgeSubcomplex p₀).ι
    let f := d ≫ pullback.fst ((ihom I).map p₀) (curry (snd I Y))
    let G := J ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫ (ihom I).map (sliceProj F)
    let P := pointOvercategoryArrowPrism W ≫ r ≫ sliceProj F
    d ≫ leftFibrationCotensorProjection p₀ I = q ≫ sliceProj W →
    f ≫ arrowEndpoint E 0 = q ≫ s.left ≫ i → f ≫ arrowEndpoint E 1 = q ≫ t.left ≫ i →
    ∀ (S : K ⊗ I ⟶ C),
      S ≫ p = P → SSet.ι₀ ≫ S = s.left ≫ i ≫ G →
      (∀ x : K _⦋0⦌, IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ S)) →
      ∀ (a : K ⟶ V), a ≫ pullback.fst p b₀ = SSet.ι₁ ≫ S →
      ∃ (c : V _⦋0⦌) (b : (sliceOver T) _⦋0⦌),
        (pullback.fst p b₀).app (op ⦋0⦌) c = (t.left ≫ i ≫ G).app (op ⦋0⦌) (sliceOne W) ∧
        (overcategoryToFixedTargetArrowFiber b₀).app (op ⦋0⦌) b = c ∧
        let v := SSet.const (X := (Δ[0] : SSet.{v + 1})) c
        let Q := Over.mk (pullback.snd (fixedTargetSource v) a)
        rightFibrations Q.hom ∧
        ∃ m : Over.mk q ⟶ Q, m.left ≫ Q.hom = q := by
  intro K T b₀ I p C V E p₀ i f G P hd hd₀ hd₁ S hS hS₀ hSCo a ha
  obtain ⟨haP, ha₀, ha₁⟩ := compactProbeArrowOfDiagram_coordinates r J hJ s t q d hd hd₀ hd₁
  obtain ⟨m, hmP, hm₀, hm₁⟩ := exists_compactProbeArrowMate_for_source hY r J hJ hCart s t q
    S hS hS₀ hSCo (compactProbeArrowOfDiagram r J d) haP ha₀ ha₁
  obtain ⟨H, hH, _⟩ := exists_compactEndpointChart_probeCylinder hY r J hJ hCart t
  let w := (t.left ≫ i ≫ G).app (op ⦋0⦌) (sliceOne W)
  have hT : SSet.ι₁ ≫ P = SSet.const T := by
    dsimp only [P]
    rw [← Category.assoc SSet.ι₁, pointOvercategoryArrowPrism_one, SSet.const_comp]
  have hw : p.app (op ⦋0⦌) w = T := by
    have h : SSet.const (X := K) w ≫ p = SSet.const T := by
      rw [← H.h₁, Category.assoc, hH, hT]
    rw [SSet.const_comp] at h
    have he := congrArg (fun f ↦ SSet.yonedaEquiv ((SSet.const (X := Δ[0]) (sliceOne W)) ≫ f)) h
    simpa only [SSet.comp_const, SSet.yonedaEquiv_const] using he
  let c := strictFiberVertex p w hw
  have hc : (pullback.fst p b₀).app (op ⦋0⦌) c = w := strictFiberVertex_fst p w hw
  have hcT : (pullback.fst p b₀ ≫ p).app (op ⦋0⦌) c = T := by
    change p.app (op ⦋0⦌) ((pullback.fst p b₀).app (op ⦋0⦌) c) = T
    rw [hc, hw]
  let b := arrowVertexInSliceOfEq ((pullback.fst p b₀).app (op ⦋0⦌) c) hcT
  have hb : (overcategoryToFixedTargetArrowFiber b₀).app (op ⦋0⦌) b = c :=
    overcategoryToFixedTargetArrowFiber_readback_vertex T c hcT
  obtain ⟨u, hu, _⟩ := exists_probeArrowMap_of_fixedTargetCylinder p T q m hmP a c
    (by rw [hm₀, ha]) (by rw [hm₁, SSet.const_comp, hc])
  let v := SSet.const (X := (Δ[0] : SSet.{v + 1})) c
  let : InnerFibration p := (EtaleSliceFibration.isCartesianFibration_targetEval hY).innerFibration
  let : V.Quasicategory := quasicategory_of_innerFibration (pullback.snd p b₀)
  have hright := IntervalCorrespondence.isRightFibration_fixedTargetSource v
  refine ⟨c, b, hc, hb, rightFibrations.pullback_snd _ _ ((isRightFibration_iff_rightFibrations _).1 hright), ?_⟩
  exact ⟨Over.homMk u hu, hu⟩

/-- Homotopic probes into a right fibration give coherently equivalent
pullbacks over the original parameter. The comparison passes through the
right fibration over the full coherent cylinder. -/
theorem exists_rightFibrationPullbackComparison_of_areHomotopic
    {K Y E : SSet.{v}} [Y.Quasicategory] {p : E ⟶ Y} (hp : rightFibrations p)
    {f g : K ⟶ Y} (h : AreHomotopic f g) :
    let P := Over.mk (pullback.snd p f)
    let Q := Over.mk (pullback.snd p g)
    ∃ m : P ⟶ Q, RightFibrationPointwiseEquivalence m := by
  intro P Q
  let J := SSet.coherentIso.{v}
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq f g).1 h)
  let v := pullback.snd p H
  let R := Over.mk (v ≫ fst K J)
  have hV : rightFibrations v := rightFibrations.pullback_snd _ _ hp
  have hF : rightFibrations (fst K J) := by
    have hJ : IsRightFibration (terminal.from J) := by
      intro n i hi
      exact SSet.coherentIso.rlp_terminal_from (horn (n + 1) i).ι inferInstance
    have hpb := IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct K J) terminalIsTerminal
    exact rightFibrations.of_isPullback hpb.flip ((isRightFibration_iff_rightFibrations _).1 hJ)
  have hR : rightFibrations R.hom := rightFibrations.comp_mem _ _ hV hF
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge v).1
    ((isRightFibration_iff_rightFibrations v).2 hV)).1
  have endMap (x : J _⦋0⦌) (a : K ⟶ Y) (hx : lift (𝟙 K) (SSet.const x) ≫ H = a) :
      ∃ i : Over.mk (pullback.snd p a) ⟶ R, RightFibrationPointwiseEquivalence i := by
    let j := lift (𝟙 K) (SSet.const x)
    let I := pullbackLeftPullbackSndIso p H j ≪≫ pullback.congrHom rfl hx
    let i := I.inv ≫ pullback.fst v j
    have hI : I.hom ≫ pullback.snd p a = pullback.snd v j := by
      have hcongr {l l' : K ⟶ Y} (h : l = l') :
          (pullback.congrHom (f₁ := p) rfl h).hom ≫ pullback.snd p l' = pullback.snd p l := by
        subst l'
        simp [pullback.congrHom]
      rw [Iso.trans_hom, Category.assoc, hcongr, pullbackLeftPullbackSndIso_hom_snd]
    have hi : i ≫ R.hom = pullback.snd p a := by
      change (I.inv ≫ pullback.fst v j) ≫ v ≫ fst K J = _
      rw [Category.assoc, pullback.condition_assoc, lift_fst, Category.comp_id, ← hI, Iso.inv_hom_id_assoc]
    have hIeq : categoricalEquivalences (pullback.fst v j) :=
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
        (hCart.isCategoricalEquivalence_pullback_fst
          ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
            (coherentIso.categoricalEquivalence_cylinder_endpoint K x)))
    let m : Over.mk (pullback.snd p a) ⟶ R := Over.homMk i hi
    refine ⟨m, (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence m
      (rightFibrations.pullback_snd _ _ hp) hR).2 ?_⟩
    exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hIeq)
  obtain ⟨i, hi⟩ := endMap SSet.coherentIso.x₀ f h₀
  obtain ⟨j, hj⟩ := endMap SSet.coherentIso.x₁ g h₁
  have hP : rightFibrations P.hom := rightFibrations.pullback_snd _ _ hp
  have hQ : rightFibrations Q.hom := rightFibrations.pullback_snd _ _ hp
  obtain ⟨k, hjk, hkj⟩ := ((rightFibrationPointwiseEquivalence_tfae j hQ hR).out 1 2).1 hj
  have hk : RightFibrationPointwiseEquivalence k :=
    ((rightFibrationPointwiseEquivalence_tfae k hR hQ).out 1 2).2 (show HasSimplicialHomotopyInverseOver k from ⟨j, hkj, hjk⟩)
  refine ⟨i ≫ k, (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hP hQ).2 ?_⟩
  have hi' := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hP hR).1 hi
  have hk' := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hR hQ).1 hk
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences] at hi' hk' ⊢
  exact categoricalEquivalences.comp_mem _ _ hi' hk'

private theorem categoricalEquivalences_fixedTargetArrowFiberPostcomp
    {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory] {j : X ⟶ Y}
    (hj : categoricalEquivalences j) (b : X _⦋0⦌) :
    categoricalEquivalences (fixedTargetArrowFiberPostcomp j b) := by
  have hEndpoint (C : SSet.{v}) [C.Quasicategory] :
      quasicategoryIsofibrations (arrowEndpoint C 1) := by
    change quasicategoryIsofibrations (arrowEndpoints C ≫ snd C C)
    exact quasicategoryIsofibrations.comp_mem _ _ (quasicategoryIsofibrations_arrowEndpoints C)
      (quasicategoryIsofibrations.of_isPullback
        (IsPullback.of_isLimit_binaryFan_of_isTerminal
          (tensorProductIsBinaryProduct C C) terminalIsTerminal)
        (SSet.quasicategoryIsofibrations_terminal_from C))
  let : (Δ[0] : SSet.{v}).Quasicategory := quasicategory_stdSimplex 0
  refine categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback (arrowEndpoint X 1) (SSet.const b)).flip
    (IsPullback.of_hasPullback (arrowEndpoint Y 1) (SSet.const (j.app (op ⦋0⦌) b))).flip
    (hEndpoint X) (hEndpoint Y) ?_ ?_
    (categoricalEquivalences.id_mem _) hj (hj.ihom_map _) ?_ ?_
  · rw [SSet.const_comp, Category.id_comp]
  · exact (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp 1 j).symm
  · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm
  · exact pullback.lift_fst _ _ _

/-- A source diagram in a strict target fibre that is homotopic to the
charted native test defines the same right fibration of arrows to the
chosen native target, over the original probe slice. -/
theorem exists_nativeProbeArrowFamilyComparison
    {K X Y : SSet.{v}} [K.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
    {j : X ⟶ Y} (hj : categoricalEquivalences j) (b : X _⦋0⦌)
    (test : K ⟶ X) (a : K ⟶ Y) (ha : AreHomotopic a (test ≫ j)) :
    let c := SSet.const (X := (Δ[0] : SSet.{v})) (j.app (op ⦋0⦌) b)
    let P := Over.mk (pullback.snd (fixedTargetSource c) a)
    let Q := Over.mk (arrowsIntoProjection test b)
    ∃ m : P ⟶ Q, RightFibrationPointwiseEquivalence m := by
  intro c P Q
  let c₀ := SSet.const (X := (Δ[0] : SSet.{v})) b
  let p₀ := fixedTargetSource c₀
  let p := fixedTargetSource c
  have h₀ : IsRightFibration p₀ := IntervalCorrespondence.isRightFibration_fixedTargetSource c₀
  have h : IsRightFibration p := IntervalCorrespondence.isRightFibration_fixedTargetSource c
  let : InnerFibration p₀ := h₀.innerFibration
  let : InnerFibration p := h.innerFibration
  let : (fixedTargetArrowFiber c₀).Quasicategory := quasicategory_of_innerFibration p₀
  let : (fixedTargetArrowFiber c).Quasicategory := quasicategory_of_innerFibration p
  have hRight := (isRightFibration_iff_rightFibrations p).1 h
  let N := Over.mk (pullback.snd p₀ test)
  let R := Over.mk (pullback.snd p (test ≫ j))
  let k := fixedTargetArrowFiberPostcomp j b
  have hk : k ≫ p = p₀ ≫ j := by
    change k ≫ pullback.fst (arrowEndpoint Y 1) c ≫ arrowEndpoint Y 0 =
      (pullback.fst (arrowEndpoint X 1) c₀ ≫ arrowEndpoint X 0) ≫ j
    rw [← Category.assoc k, show k ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
      Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, Category.assoc]
  let l : N.left ⟶ R.left := pullback.lift (pullback.fst p₀ test ≫ k) (pullback.snd p₀ test) (by
    rw [Category.assoc, hk, pullback.condition_assoc])
  have hl : categoricalEquivalences l := by
    exact categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback p₀ test).flip (IsPullback.of_hasPullback p (test ≫ j)).flip
      h₀.isCartesianFibration.quasicategoryIsofibrations h.isCartesianFibration.quasicategoryIsofibrations
      (Category.id_comp _).symm hk.symm (categoricalEquivalences.id_mem _) hj
      (categoricalEquivalences_fixedTargetArrowFiberPostcomp hj b)
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm) (pullback.lift_fst _ _ _)
  let v : Q ⟶ N := Over.homMk (arrowsIntoToStrictTarget test b)
    (arrowsIntoToStrictTarget_snd test b)
  let w : N ⟶ R := Over.homMk l (pullback.lift_snd _ _ _)
  have hQ : rightFibrations Q.hom := rightFibrations_arrowsIntoProjection test b
  have hR : rightFibrations R.hom := rightFibrations.pullback_snd _ _ hRight
  have hP : rightFibrations P.hom := rightFibrations.pullback_snd _ _ hRight
  have hvw : RightFibrationPointwiseEquivalence (v ≫ w) :=
    (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hQ hR).2
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_arrowsIntoToStrictTarget test b) hl))
  obtain ⟨u, hu₁, hu₂⟩ := ((rightFibrationPointwiseEquivalence_tfae (v ≫ w) hQ hR).out 1 2).1 hvw
  have hu := ((rightFibrationPointwiseEquivalence_tfae u hR hQ).out 1 2).2
    (show HasSimplicialHomotopyInverseOver u from ⟨v ≫ w, hu₂, hu₁⟩)
  obtain ⟨i, hi⟩ := exists_rightFibrationPullbackComparison_of_areHomotopic hRight ha
  refine ⟨i ≫ u, (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hP hQ).2 ?_⟩
  have hi' := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hP hR).1 hi
  have hu' := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hR hQ).1 hu
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences] at hi' hu' ⊢
  exact categoricalEquivalences.comp_mem _ _ hi' hu'


/-- A relative inner triangle whose two short cylinders and their partial
filler are prescribed over a fixed base cylinder. -/
theorem exists_relativeProbeInnerTriangle {A K E B : SSet.{v}} {p : E ⟶ B}
    [InnerFibration p] (i : A ⟶ K) [Mono i]
    (F G : K ⊗ (Δ[1] : SSet.{v}) ⟶ E) (T : K ⊗ (Δ[2] : SSet.{v}) ⟶ B)
    (V : A ⊗ (Δ[2] : SSet.{v}) ⟶ E)
    (hJoin : K ◁ stdSimplex.δ (0 : Fin 2) ≫ F = K ◁ stdSimplex.δ (1 : Fin 2) ≫ G)
    (hF : F ≫ p = K ◁ stdSimplex.δ (2 : Fin 3) ≫ T)
    (hG : G ≫ p = K ◁ stdSimplex.δ (0 : Fin 3) ≫ T)
    (hV : V ≫ p = (i ▷ (Δ[2] : SSet.{v})) ≫ T)
    (hVF : A ◁ stdSimplex.δ (2 : Fin 3) ≫ V = (i ▷ (Δ[1] : SSet.{v})) ≫ F)
    (hVG : A ◁ stdSimplex.δ (0 : Fin 3) ≫ V = (i ▷ (Δ[1] : SSet.{v})) ≫ G) :
    ∃ U : K ⊗ (Δ[2] : SSet.{v}) ⟶ E, U ≫ p = T ∧
      K ◁ stdSimplex.δ (2 : Fin 3) ≫ U = F ∧ K ◁ stdSimplex.δ (0 : Fin 3) ≫ U = G ∧
      (i ▷ (Δ[2] : SSet.{v})) ≫ U = V := by
  let Q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  let q : (ihom K).obj E ⟶ Q.pt := Q.π
  let f₁ : Q.pt ⟶ (ihom A).obj E := Q.fst
  let f₂ : Q.pt ⟶ (ihom K).obj B := Q.snd
  have hq₁ : q ≫ f₁ = (pre i).app E := Q.π_fst
  have hq₂ : q ≫ f₂ = (ihom K).map p := Q.π_snd
  let : InnerFibration q := innerFibration_pullbackObjObjπ Q
  have hb : curry V ≫ (ihom A).map p = curry T ≫ (pre i).app B := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_pre_app, uncurry_curry, uncurry_curry, hV]
  let b : (Δ[2] : SSet.{v}) ⟶ Q.pt := pullback.lift (curry V) (curry T) hb
  have hb₁ : b ≫ f₁ = curry V := pullback.lift_fst _ _ _
  have hb₂ : b ≫ f₂ = curry T := pullback.lift_snd _ _ _
  have hj : stdSimplex.δ (0 : Fin 2) ≫ curry F = stdSimplex.δ (1 : Fin 2) ≫ curry G := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry, hJoin]
  let face (k : Fin 3) (D : K ⊗ (Δ[1] : SSet.{v}) ⟶ E)
      (hD : D ≫ p = K ◁ stdSimplex.δ k ≫ T)
      (hVD : A ◁ stdSimplex.δ k ≫ V = (i ▷ (Δ[1] : SSet.{v})) ≫ D) :
      stdSimplex.δ k ≫ b = curry D ≫ q := by
    apply Q.isPullback.hom_ext
    · change (stdSimplex.δ k ≫ b) ≫ f₁ = (curry D ≫ q) ≫ f₁
      rw [Category.assoc, Category.assoc, hb₁, hq₁]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_pre_app, uncurry_curry, uncurry_curry, hVD]
    · change (stdSimplex.δ k ≫ b) ≫ f₂ = (curry D ≫ q) ≫ f₂
      rw [Category.assoc, Category.assoc, hb₂, hq₂]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_right, uncurry_curry, uncurry_curry, hD]
  obtain ⟨D, hD₂, hD₀, hDq⟩ := exists_triangle_of_innerFibration q hj b
    (face _ F hF hVF) (face _ G hG hVG)
  have hD₁ : D ≫ (pre i).app E = curry V := by
    rw [← hq₁, ← Category.assoc, hDq, hb₁]
  have hDp : D ≫ (ihom K).map p = curry T := by
    rw [← hq₂, ← Category.assoc, hDq, hb₂]
  refine ⟨uncurry D, ?_, ?_, ?_, ?_⟩
  · rw [← uncurry_natural_right, hDp, uncurry_curry]
  · rw [← uncurry_natural_left, hD₂, uncurry_curry]
  · rw [← uncurry_natural_left, hD₀, uncurry_curry]
  · rw [← uncurry_pre_app, hD₁, uncurry_curry]

/-- A relative last triangle whose long side and Cartesian final side
are prescribed, with the supplied partial triangle retained. -/
theorem exists_relativeProbeLastOuterTriangle {A K E B : SSet.{v}} {p : E ⟶ B}
    (hp : IsCartesianFibration p) (i : A ⟶ K) [Mono i]
    (F G : K ⊗ (Δ[1] : SSet.{v}) ⟶ E) (T : K ⊗ (Δ[2] : SSet.{v}) ⟶ B)
    (V : A ⊗ (Δ[2] : SSet.{v}) ⟶ E)
    (he : ∀ x : K _⦋0⦌, IsCartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ G))
    (hJoin : K ◁ stdSimplex.δ (0 : Fin 2) ≫ F = K ◁ stdSimplex.δ (0 : Fin 2) ≫ G)
    (hF : F ≫ p = K ◁ stdSimplex.δ (1 : Fin 3) ≫ T)
    (hG : G ≫ p = K ◁ stdSimplex.δ (0 : Fin 3) ≫ T)
    (hV : V ≫ p = (i ▷ (Δ[2] : SSet.{v})) ≫ T)
    (hVF : A ◁ stdSimplex.δ (1 : Fin 3) ≫ V = (i ▷ (Δ[1] : SSet.{v})) ≫ F)
    (hVG : A ◁ stdSimplex.δ (0 : Fin 3) ≫ V = (i ▷ (Δ[1] : SSet.{v})) ≫ G) :
    ∃ U : K ⊗ (Δ[2] : SSet.{v}) ⟶ E, U ≫ p = T ∧
      K ◁ stdSimplex.δ (1 : Fin 3) ≫ U = F ∧ K ◁ stdSimplex.δ (0 : Fin 3) ≫ U = G ∧
      (i ▷ (Δ[2] : SSet.{v})) ≫ U = V := by
  let H := horn₂₂.isPushout.{v}
  let j := (horn 2 (2 : Fin 3)).ι
  have hι₁ : horn₂₂.ι₀₂.{v} ≫ j = stdSimplex.δ (1 : Fin 3) := by simp [j]
  have hι₀ : horn₂₂.ι₁₂.{v} ≫ j = stdSimplex.δ (0 : Fin 3) := by simp [j]
  have hj : stdSimplex.δ (0 : Fin 2) ≫ curry F = stdSimplex.δ (0 : Fin 2) ≫ curry G := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry, hJoin]
  let d := H.desc (curry F) (curry G) hj
  have hd₁ : horn₂₂.ι₀₂ ≫ d = curry F := H.inl_desc _ _ _
  have hd₀ : horn₂₂.ι₁₂ ≫ d = curry G := H.inr_desc _ _ _
  have hV' : curry V ≫ (ihom A).map p = curry T ≫ (pre i).app B := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_pre_app, uncurry_curry, uncurry_curry, hV]
  have baseFace (k : Fin 3) (D : K ⊗ (Δ[1] : SSet.{v}) ⟶ E)
      (hD : D ≫ p = K ◁ stdSimplex.δ k ≫ T) :
      curry D ≫ (ihom K).map p = stdSimplex.δ k ≫ curry T := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry, hD]
  have partialFace (k : Fin 3) (D : K ⊗ (Δ[1] : SSet.{v}) ⟶ E)
      (hD : A ◁ stdSimplex.δ k ≫ V = (i ▷ (Δ[1] : SSet.{v})) ≫ D) :
      curry D ≫ (pre i).app E = stdSimplex.δ k ≫ curry V := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry, uncurry_curry, hD]
  have hdP : d ≫ (ihom K).map p = j ≫ curry T := H.hom_ext
    (by rw [← Category.assoc, hd₁, ← Category.assoc, hι₁, baseFace _ _ hF])
    (by rw [← Category.assoc, hd₀, ← Category.assoc, hι₀, baseFace _ _ hG])
  have hdV : d ≫ (pre i).app E = j ≫ curry V := H.hom_ext
    (by rw [← Category.assoc, hd₁, ← Category.assoc, hι₁, partialFace _ _ hVF])
    (by rw [← Category.assoc, hd₀, ← Category.assoc, hι₀, partialFace _ _ hVG])
  have he' (x : K _⦋0⦌) : IsCartesianEdge p
      (lastOuterHornFinalEdge 0 ≫ d ≫ evalAtVertex x E) := by
    rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_zero_eq, ← Category.assoc, hd₀,
      comp_evalAtVertex, uncurry_curry]
    exact he x
  obtain ⟨l, hl, hlV, hlT⟩ :=
    AdjointFunctorCategories.fillRelativeCartesianOuterHorn i hp 0 d (curry V) (curry T)
      hdV hdP hV' he'
  have hl' : j ≫ l = d := hl
  have hl₁ : stdSimplex.δ (1 : Fin 3) ≫ l = curry F := by rw [← hι₁, Category.assoc, hl', hd₁]
  have hl₀ : stdSimplex.δ (0 : Fin 3) ≫ l = curry G := by rw [← hι₀, Category.assoc, hl', hd₀]
  refine ⟨uncurry l, ?_, ?_, ?_, ?_⟩
  · rw [← uncurry_natural_right, hlT, uncurry_curry]
  · rw [← uncurry_natural_left, hl₁, uncurry_curry]
  · rw [← uncurry_natural_left, hl₀, uncurry_curry]
  · rw [← uncurry_pre_app, hlV, uncurry_curry]


end
end HigherToposTheory
