module

public import HigherToposTheory.Chapter7.CompactArrowCommaProbeDiagram
import all HigherToposTheory.Chapter7.CompactArrowCommaProbeComparison
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter7.CompactArrowCommaTargetChart
import all HigherToposTheory.Chapter7.CompactArrowPointComma
import all HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter4.PointedYonedaTransport
import all HigherToposTheory.Chapter6.NTopoi

/-!
# The retained transport square of the compact probe arrow

The map into the strict fixed-target arrow family keeps the actual
Cartesian target transport and the two triangles that define its mate.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SliceClassification (sliceProj sliceOver sliceOne)
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section


/-- The pair of transport triangles restricts along the same parameter
map on its base and on both of its fixed sides. -/
@[expose] def ProbeTransportTriangles.precomp {K A E B : SSet.{v}} {p : E ⟶ B}
    {P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B} {s t : K ⊗ (Δ[1] : SSet.{v}) ⟶ E}
    (M : ProbeTransportTriangles p P s t) (i : A ⟶ K) :
    ProbeTransportTriangles p ((i ▷ (Δ[1] : SSet.{v})) ≫ P) ((i ▷ (Δ[1] : SSet.{v})) ≫ s) ((i ▷ (Δ[1] : SSet.{v})) ≫ t) where
  first := (i ▷ (Δ[2] : SSet.{v})) ≫ M.first
  second := (i ▷ (Δ[2] : SSet.{v})) ≫ M.second
  first_base := by rw [Category.assoc, M.first_base, MonoidalCategory.whisker_exchange_assoc]
  second_base := by rw [Category.assoc, M.second_base, MonoidalCategory.whisker_exchange_assoc]
  target_face := by rw [MonoidalCategory.whisker_exchange_assoc, M.target_face]
  source_face := by rw [MonoidalCategory.whisker_exchange_assoc, M.source_face]
  diagonal := by rw [MonoidalCategory.whisker_exchange_assoc, M.diagonal, MonoidalCategory.whisker_exchange_assoc]

/-- The terminal arrow of the pair has the prescribed terminal endpoints
and repeats the terminal probe in its base. -/
theorem ProbeTransportTriangles.terminal_coordinates {K E B : SSet.{v}} {p : E ⟶ B}
    {P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B} {s t : K ⊗ (Δ[1] : SSet.{v}) ⟶ E}
    (M : ProbeTransportTriangles p P s t) :
    let m := K ◁ stdSimplex.δ (0 : Fin 3) ≫ M.second
    m ≫ p = fst K (Δ[1] : SSet.{v}) ≫ SSet.ι₁ ≫ P ∧
      SSet.ι₀ ≫ m = SSet.ι₁ ≫ s ∧ SSet.ι₁ ≫ m = SSet.ι₁ ≫ t := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Category.assoc, M.second_base, ← Category.assoc (K ◁ stdSimplex.δ (0 : Fin 3)),
      ← whiskerLeft_comp, probeTriangle_repeat_target, whiskerLeft_comp, Category.assoc,
      probeFace_one, Category.assoc, whiskerLeft_fst_assoc]
  · rw [← Category.assoc, probeVertex_one, Category.assoc, M.source_face]
  · rw [← Category.assoc, probeVertex_two, Category.assoc, ← M.diagonal, ← Category.assoc,
      ← probeVertex_two, Category.assoc, M.target_face]

/-- Construct the actual coherent transported square for a vertical
arrow family using the specified transports on the original probe slice. -/
theorem exists_probeTransportTriangles_over
    {D K E B : SSet.{v}} {p : E ⟶ B} (hp : IsCartesianFibration p) (hq : IsCocartesianFibration p)
    (P : K ⊗ (Δ[1] : SSet.{v}) ⟶ B) (q : D ⟶ K)
    (a : D ⊗ (Δ[1] : SSet.{v}) ⟶ E) (s t : K ⊗ (Δ[1] : SSet.{v}) ⟶ E)
    (ha : a ≫ p = fst D (Δ[1] : SSet.{v}) ≫ q ≫ SSet.ι₀ ≫ P)
    (hs : s ≫ p = P) (ht : t ≫ p = P)
    (ha₀ : SSet.ι₀ ≫ a = q ≫ SSet.ι₀ ≫ s)
    (ha₁ : SSet.ι₁ ≫ a = q ≫ SSet.ι₀ ≫ t)
    (hC : ∀ x : K _⦋0⦌, IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ s)) :
    ∃ M : ProbeTransportTriangles p ((q ▷ (Δ[1] : SSet.{v})) ≫ P) ((q ▷ (Δ[1] : SSet.{v})) ≫ s) ((q ▷ (Δ[1] : SSet.{v})) ≫ t),
      D ◁ stdSimplex.δ (2 : Fin 3) ≫ M.first = a := by
  let Q := q ▷ (Δ[1] : SSet.{v})
  obtain ⟨hQ₀, hQ₁⟩ := probeEndpoint_whiskerRight q
  have ha' : a ≫ p = D ◁ (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2)) ≫ Q ≫ P := by
    rw [ha, whiskerLeft_comp, Category.assoc, probeFace_zero, Category.assoc, whiskerLeft_fst_assoc,
      ← Category.assoc SSet.ι₀, show SSet.ι₀ ≫ Q = q ≫ SSet.ι₀ from hQ₀, Category.assoc]
  have hs' : (Q ≫ s) ≫ p = Q ≫ P := by rw [Category.assoc, hs]
  have ht' : (Q ≫ t) ≫ p = Q ≫ P := by rw [Category.assoc, ht]
  have ha₁' : SSet.ι₁ ≫ a = SSet.ι₀ ≫ Q ≫ t := by
    rw [ha₁, ← Category.assoc SSet.ι₀, show SSet.ι₀ ≫ Q = q ≫ SSet.ι₀ from hQ₀, Category.assoc]
  have ha₀' : D ◁ stdSimplex.δ (1 : Fin 2) ≫ Q ≫ s = D ◁ stdSimplex.δ (1 : Fin 2) ≫ a := by
    rw [probeFace_zero, Category.assoc, ← Category.assoc SSet.ι₀,
      show SSet.ι₀ ≫ Q = q ≫ SSet.ι₀ from hQ₀, Category.assoc, Category.assoc, ha₀]
  have hC' (x : D _⦋0⦌) : IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ Q ≫ s) := by
    rw [← Category.assoc, show IntervalCorrespondence.intervalEdge x ≫ Q = _ from
      intervalEdge_whiskerRight_probe q x]
    exact hC _
  obtain ⟨U,V,hUP,hU₂,hU₀,hVP,hV₂,hV₁,_⟩ :=
    exists_transportNativeProbeArrowFamily hp hq (Q ≫ P) a (Q ≫ t) (Q ≫ s) ha' ht' hs' ha₁' ha₀' hC'
  exact ⟨⟨U,V,hUP,hVP,hU₀,hV₂,hV₁.symm⟩, hU₂⟩

/-- Keep the actual target transport and its two triangles in the
compact-arrow family map. Both vertical arrows and the probe coordinate
are recovered through their literal projections. -/
theorem exists_compactProbeArrowFamilyMapWithTriangles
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
        ∃ H : SSet.Homotopy (t.left ≫ i ≫ G)
            (SSet.const ((t.left ≫ i ≫ G).app (op ⦋0⦌) (sliceOne W))),
          H.h ≫ p = P ∧
          (∀ x : K _⦋0⦌, IsCartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ H.h)) ∧
          ∃ M : ProbeTransportTriangles p ((q ▷ I) ≫ P) ((q ▷ I) ≫ S) ((q ▷ I) ≫ H.h),
            D ◁ stdSimplex.δ (2 : Fin 3) ≫ M.first = compactProbeArrowOfDiagram r J d ∧
            let v := SSet.const (X := (Δ[0] : SSet.{v + 1})) c
            let Q := Over.mk (pullback.snd (fixedTargetSource v) a)
            rightFibrations Q.hom ∧
            ∃ m : Over.mk q ⟶ Q, m.left ≫ Q.hom = q ∧
              m.left ≫ pullback.fst (fixedTargetSource v) a ≫ pullback.fst (arrowEndpoint V 1) v ≫
                (ihom I).map (pullback.fst p b₀) =
                  horizontalArrowDiagram (D ◁ stdSimplex.δ (0 : Fin 3) ≫ M.second) := by
  intro K T b₀ I p C V E p₀ i f G P hd hd₀ hd₁ S hS hS₀ hSCo a ha
  obtain ⟨haP, ha₀, ha₁⟩ := compactProbeArrowOfDiagram_coordinates r J hJ s t q d hd hd₀ hd₁
  obtain ⟨H, hH, hHC⟩ := exists_compactEndpointChart_probeCylinder hY r J hJ hCart t
  have hP₀ : SSet.ι₀ ≫ P = sliceProj W ≫ r ≫ sliceProj F := by
    dsimp only [P]
    rw [← Category.assoc SSet.ι₀, pointOvercategoryArrowPrism_zero]
  obtain ⟨M, hM⟩ := exists_probeTransportTriangles_over
    (EtaleSliceFibration.isCartesianFibration_targetEval hY) (isCocartesianFibration_arrowEndpoint_one Y)
    P q (compactProbeArrowOfDiagram r J d) S H.h
    (by rwa [hP₀]) hS hH (by rw [ha₀, hS₀]) (by rw [ha₁, H.h₀]) hSCo
  let m := D ◁ stdSimplex.δ (0 : Fin 3) ≫ M.second
  obtain ⟨hm, hm₀', hm₁'⟩ := M.terminal_coordinates
  obtain ⟨_, hq₁⟩ := probeEndpoint_whiskerRight q
  have hm₀ : SSet.ι₀ ≫ m = q ≫ SSet.ι₁ ≫ S := by
    rw [hm₀', ← Category.assoc, hq₁, Category.assoc]
  have hm₁ : SSet.ι₁ ≫ m =
      SSet.const ((t.left ≫ i ≫ G).app (op ⦋0⦌) (sliceOne W)) := by
    rw [hm₁', ← Category.assoc, hq₁, Category.assoc, H.h₁, SSet.comp_const]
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
  have hmP : m ≫ p = SSet.const T := by
    rw [hm, ← Category.assoc SSet.ι₁, hq₁, Category.assoc, hT, SSet.comp_const, SSet.comp_const]
  obtain ⟨u, hu, huA⟩ := exists_probeArrowMap_of_fixedTargetCylinder p T q m hmP a c
    (by rw [hm₀, ha]) (by rw [hm₁, SSet.const_comp, hc])
  let v := SSet.const (X := (Δ[0] : SSet.{v + 1})) c
  let : InnerFibration p := (EtaleSliceFibration.isCartesianFibration_targetEval hY).innerFibration
  let : V.Quasicategory := quasicategory_of_innerFibration (pullback.snd p b₀)
  have hright := IntervalCorrespondence.isRightFibration_fixedTargetSource v
  refine ⟨c, b, hc, hb, H, hH, hHC, M, hM,
    rightFibrations.pullback_snd _ _ ((isRightFibration_iff_rightFibrations _).1 hright), ?_⟩
  exact ⟨Over.homMk u hu, hu, huA⟩

end
end HigherToposTheory
