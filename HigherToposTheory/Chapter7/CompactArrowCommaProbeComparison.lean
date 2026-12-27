module

public import HigherToposTheory.Chapter7.CompactArrowCommaTargetChart
public import HigherToposTheory.Chapter7.CompactArrowCommaRelativeHom

/-!
# Native product comparison at a compact comma probe

The actual Cartesian endpoint square supplies the source of the native
relative Hom test, with its endpoint projection and probe projection.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SliceClassification (sliceProj sliceOver)
open HigherToposTheory.RelativeHomotopyBoundary (typedSlicePullback)
open HigherToposTheory.ElementaryToposCartesianClosed (IsProductWithFunctor)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

private theorem exists_arrowProbeNativeTestIso
    {C X : SSet.{v + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{v, v + 1} X)
    {V : (Δ[1] : SSet.{v + 1}) ⟶ (ihom (Δ[1] : SSet.{v + 1})).obj X}
    (hV : HigherToposTheory.IsCartesianEdge (arrowEndpoint X 1) V)
    (α : (Δ[1] : SSet.{v + 1}) ⟶ X) (hα : V ≫ arrowEndpoint X 1 = α)
    {G : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hG : (slicePullbackCorrespondence α).IsAssociatedRight G)
    (g : C ⟶ sliceOver (edgeVertex α 1)) (w : C _⦋0⦌)
    (b : mk (overcategoryVertex (edgeOfMap α)) ≅ mk (g.app (op ⦋0⦌) w)) :
    let f := edgeOfMap α
    let w₀ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ V)
    let w₁ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ V)
    let hFaces := arrowSquare_target_faces f (hα.trans (Equiv.symm_apply_apply _ _).symm)
    let x := arrowVertexInSliceOfEq w₀ hFaces.1
    let a := arrowVertexInSliceOfEq w₁ hFaces.2
    ∀ {P : sliceOver (edgeVertex α 1) ⟶ sliceOver (edgeVertex α 1)}
      {test : C ⟶ sliceOver (edgeVertex α 1)},
      IsProductWithFunctor a P → AreHomotopic test (g ≫ P) →
      ∃ F : simplicialOvercategory (edgeEndpointPoint α 0) ⟶
          simplicialOvercategory (edgeEndpointPoint α 1),
        IsQuasicategoryLeftAdjoint F G ∧
        ∃ (l : Edge (F.app (op ⦋0⦌) x) a)
          (r : Edge (F.app (op ⦋0⦌) x) (overcategoryVertex f))
          (l' : mk (test.app (op ⦋0⦌) w) ⟶ mk a)
          (r' : mk (test.app (op ⦋0⦌) w) ⟶ mk (g.app (op ⦋0⦌) w))
          (i : mk (F.app (op ⦋0⦌) x) ≅ mk (test.app (op ⦋0⦌) w)),
          (l.map (sliceProj (edgeVertex α 1))).edge =
            SSet.yonedaEquiv (V ≫ arrowEndpoint X 0) ∧
          (r.map (sliceProj (edgeVertex α 1))).edge = (arrowVertexEdge w₀).edge ∧
          i.hom ≫ l' = homMk l ∧ i.hom ≫ r' = homMk r ≫ b.hom := by
  intro f w₀ w₁ hFaces x a P test hP htest
  let : (sliceOver (edgeVertex α 1)).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨F, hF, l, r, hl, hr, ⟨hProd⟩⟩ := exists_arrowProbePostcomposeProduct hX hV α hα hG
  obtain ⟨l', r', i, _, hl', hr'⟩ := exists_nativeTestIso_of_product
    (isInfinityTopos_simplicialOvercategory hX (edgeVertex α 1)) g a hP htest w
    (homMk l) (homMk r) hProd b
  exact ⟨F, hF, l, r, l', r', i, hl, hr, hl', hr'⟩

private theorem overcategoryVertex_transport_of_edge
    {Y : SSet.{v}} {x T T' : Y _⦋0⦌} (f : Edge x T) (h : T = T') :
    (eqToHom (congrArg (@sliceOver Y) h.symm)).app (op ⦋0⦌)
        (overcategoryVertex (f.ofEq rfl h)) = overcategoryVertex f := by
  subst T'
  rfl

/-- Compare postcomposition of the actual transported compact endpoint
with the chosen native test. The probe factor comes from the actual
target counit square. Both product projections are recorded in the
target homotopy category. -/
theorem exists_actualCompactProbeNativeTestIso
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F : Y _⦋0⦌) (r : Y ⟶ sliceOver F) (σ : Y ⟶ arrowPointComma F)
    (hs : σ ≫ arrowPointCommaSlice F = r) (hb : σ ≫ arrowPointCommaBase F = 𝟙 Y)
    {B : SSet.{v + 1}} (p : B ⟶ Y) (j : B ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hj : j ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = p)
    (e : (Δ[1] : SSet.{v + 1}) ⟶ B)
    (he : HigherToposTheory.IsCartesianEdge (pullback.snd (arrowEndpoint (sliceOver F) 1) r) (e ≫ j))
    (hσ : HigherToposTheory.IsCartesianEdge (arrowEndpoint Y 1)
      ((e ≫ p) ≫ σ ≫ arrowPointCommaEval F)) :
    let probe := e ≫ p
    let α := probe ≫ r ≫ sliceProj F
    let V := e ≫ j ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫
      (ihom (Δ[1] : SSet.{v + 1})).map (sliceProj F)
    let R := probe ≫ σ ≫ arrowPointCommaEval F
    let a := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ R)
    let T := (arrowEndpoint Y 0).app (op ⦋0⦌) a
    let W := (arrowEndpoint Y 1).app (op ⦋0⦌) a
    let f := arrowVertexEdge a
    ∃ (hT : edgeVertex α 1 = T) (hW : edgeVertex probe 1 = W)
      (hα : V ≫ arrowEndpoint Y 1 = α),
      let w₀ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ V)
      let w₁ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ V)
      let k := edgeOfMap α
      let hFaces := arrowSquare_target_faces k (hα.trans (Equiv.symm_apply_apply _ _).symm)
      let x := arrowVertexInSliceOfEq w₀ hFaces.1
      let a₁ := arrowVertexInSliceOfEq w₁ hFaces.2
      let w := overcategoryVertex ((edgeOfMap probe).ofEq rfl hW)
      ∀ {g : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)},
        (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight g →
        let g₁ : sliceOver W ⟶ sliceOver (edgeVertex α 1) :=
          typedSlicePullback f g ≫ eqToHom (congrArg (@sliceOver Y) hT.symm)
        ∀ {G : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
          simplicialOvercategory (edgeEndpointPoint α 0)},
          (slicePullbackCorrespondence α).IsAssociatedRight G →
          ∀ {P : sliceOver (edgeVertex α 1) ⟶ sliceOver (edgeVertex α 1)}
            {test : sliceOver W ⟶ sliceOver (edgeVertex α 1)},
            IsProductWithFunctor a₁ P → AreHomotopic test (g₁ ≫ P) →
            ∃ L : simplicialOvercategory (edgeEndpointPoint α 0) ⟶
                simplicialOvercategory (edgeEndpointPoint α 1),
              IsQuasicategoryLeftAdjoint L G ∧
              ∃ (b : mk (overcategoryVertex k) ≅ mk (g₁.app (op ⦋0⦌) w))
                (l : Edge (L.app (op ⦋0⦌) x) a₁)
                (r' : Edge (L.app (op ⦋0⦌) x) (overcategoryVertex k))
                (l' : mk (test.app (op ⦋0⦌) w) ⟶ mk a₁)
                (r'' : mk (test.app (op ⦋0⦌) w) ⟶ mk (g₁.app (op ⦋0⦌) w))
                (i : mk (L.app (op ⦋0⦌) x) ≅ mk (test.app (op ⦋0⦌) w)),
                (l.map (sliceProj (edgeVertex α 1))).edge =
                  SSet.yonedaEquiv (V ≫ arrowEndpoint Y 0) ∧
                (r'.map (sliceProj (edgeVertex α 1))).edge = (arrowVertexEdge w₀).edge ∧
                i.hom ≫ l' = homMk l ∧ i.hom ≫ r'' = homMk r' ≫ b.hom := by
  intro probe α V R a T W f
  obtain ⟨hT, hW, hBase⟩ := targetCounitChart_probeFactor hY F r σ hs hb (e ≫ p) hσ
  obtain ⟨hα, hCart⟩ := compactEndpointChart_probeArrow hY F r p j hj e he
  refine ⟨hT, hW, hα, ?_⟩
  intro w₀ w₁ k hFaces x a₁ w g hg g₁ G hG P test hP htest
  obtain ⟨b⟩ := hBase hg
  let S : sliceOver T ⟶ sliceOver (edgeVertex α 1) := eqToHom (congrArg (@sliceOver Y) hT.symm)
  let b₀ := (mapHomotopyCategory S).mapIso b
  have hb₀ : (mapHomotopyCategory S).obj (mk (overcategoryVertex ((edgeOfMap α).ofEq rfl hT))) =
      mk (overcategoryVertex k) := congrArg mk (overcategoryVertex_transport_of_edge k hT)
  let b₁ : mk (overcategoryVertex k) ≅ mk (g₁.app (op ⦋0⦌) w) := eqToIso hb₀.symm ≪≫ b₀
  obtain ⟨L, hL, l, r', l', r'', i, hl, hr, hi₁, hi₂⟩ :=
    exists_arrowProbeNativeTestIso hY hCart α hα hG g₁ w b₁ hP htest
  exact ⟨L, hL, b₁, l, r', l', r'', i, hl, hr, hi₁, hi₂⟩

end
end HigherToposTheory
