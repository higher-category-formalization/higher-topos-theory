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
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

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


end
end HigherToposTheory
