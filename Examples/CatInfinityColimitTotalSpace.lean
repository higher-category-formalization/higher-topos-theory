module

import HigherToposTheory.Chapter3.CatInfinityColimitTotalSpace
import all Examples.LeftConeDerivedComparison

/-! Moving (nonconstant) witness for **HTT Corollary 3.3.4.3** in
`HigherToposTheory/Chapter3/CatInfinityColimitTotalSpace.lean`.

Over `K = N(Discrete Bool)`, take the nonconstant contravariant quasicategory diagram
`posQuasi : (OrdinaryLeftCone (Discrete Bool))ᵒᵖ ⥤ SSet.{0}` sending `true ↦ Δ⁰`,
`false ↦ N(∅)` and the cone point to `Δ⁰`. Its marked unstraightening
`q : X̄ ⟶ N(Discrete Bool)◁` is classified by `χ = leftConeStrictNerve posQuasi _`, which is a
colimit diagram in `Cat∞` (HTT Proposition 3.3.4.2). The restriction `X = X̄ ×_{K◁} K ⟶ K`,
with one point over `true` and nothing over `false`, is classified by the restriction `χ₀` of
`χ`, so Corollary 3.3.4.3 applies: the colimit `colim(χ₀)♮` and `X♮` are isomorphic in the
homotopy category of `Set⁺_Δ`, and they map by Cartesian equivalences into a common object.
The canonical isomorphism `classifiedColimitApexIso` is built from the explicit data and its
cospan and naturality equations are checked. We also check that the underlying diagram
`posQuasi` is nonempty over `true` and empty over `false`: the hypotheses of the corollary are
met by a genuinely nonconstant diagram. -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace CatInfinityColimitTotalSpaceExamples

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev posQuasi : (OrdinaryLeftCone (Discrete Bool))ᵒᵖ ⥤ SSet.{0} :=
  LeftConeDerivedComparisonExamples.posDiagram ⋙ MarkedSSet.forget

private theorem posQuasi_quasicategory (z : (OrdinaryLeftCone (Discrete Bool))ᵒᵖ) :
    (posQuasi.obj z).Quasicategory :=
  (LeftConeDerivedComparisonExamples.posDiagram_fibrant z).1

-- `posQuasi` is genuinely nonconstant on `Discrete Bool`.
example : Nonempty (posQuasi.obj (op (Join.right (Discrete.mk true))) _⦋0⦌) ∧
    IsEmpty (posQuasi.obj (op (Join.right (Discrete.mk false))) _⦋0⦌) :=
  ⟨⟨SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))⟩,
    LeftConeDerivedComparisonExamples.isEmpty_emptyMarked (op ⦋0⦌)⟩

-- The unstraightening of `posQuasi` is classified by `leftConeStrictNerve`, which is a
-- limit diagram in `Cat∞ᵒᵖ` (a colimit diagram in `Cat∞`) by HTT Proposition 3.3.4.2.
private theorem pos_classified_limit :
    let R := discreteNaturalMarkedPresheaf posQuasi posQuasi_quasicategory
    let φ := leftConeOrdinaryAugmentation (Discrete Bool)
    let q := unstraighteningProjection φ R
    let hq : IsCartesianFibration q :=
      isCartesianFibration_unstraightening φ R
        (discreteNaturalMarkedPresheaf_isNaturallyMarked posQuasi posQuasi_quasicategory)
    let χ := leftConeStrictNerve posQuasi posQuasi_quasicategory
    ClassifiesCartesianFibration q χ ∧
      ClassifierLeftConeIsLimit χ ∧
      IsCartesianEquivalence (leftConeRestrictionInclusion q hq) ∧
      absoluteCartesianEquivalences
        (naturalBaseChangeMap
          (IsPullback.of_hasPullback q (simplicialLeftConeDiagram.app (nerve (Discrete Bool)))) hq) := by
  intro R φ q hq χ
  have hχ : ClassifiesCartesianFibration q χ :=
    classifiesCartesianFibration_leftConeUnstraightening posQuasi posQuasi_quasicategory
  -- Compare `q` with `leftConeUnstraighteningProjection posDiagram` via natural marking equality.
  let posM := LeftConeDerivedComparisonExamples.posDiagram
  have hposF := LeftConeDerivedComparisonExamples.posDiagram_fibrant
  have hIsoDiag : RelativeNerve.relativeNerveEquivalenceMarkedDiagram posQuasi posQuasi_quasicategory ≅
      posM :=
    NatIso.ofComponents (fun z ↦
      { hom := ⟨𝟙 _, fun {e} _ ↦ by
          rw [Category.comp_id]
          cases z with | op z =>
          cases z with
          | left _ => exact trivial
          | right b =>
            cases b with | mk bv =>
            cases bv
            · exact False.elim ((LeftConeDerivedComparisonExamples.isEmpty_emptyMarked (op ⦋1⦌)).false
                (SSet.yonedaEquiv e))
            · exact trivial⟩
        inv := ⟨𝟙 _, fun {e} _ ↦ by
          rw [Category.comp_id]
          cases z with | op z =>
          cases z with
          | left _ =>
            have hconst : e = SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))) :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [hconst]
            exact ((RelativeNerve.relativeNerveEquivalenceMarkedDiagram posQuasi
              posQuasi_quasicategory).obj _).const_mem _
          | right b =>
            cases b with | mk bv =>
            cases bv
            · exact False.elim ((LeftConeDerivedComparisonExamples.isEmpty_emptyMarked (op ⦋1⦌)).false
                (SSet.yonedaEquiv e))
            · have hconst : e = SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))) :=
                stdSimplex.isTerminalObj₀.hom_ext _ _
              rw [hconst]
              exact ((RelativeNerve.relativeNerveEquivalenceMarkedDiagram posQuasi
                posQuasi_quasicategory).obj _).const_mem _⟩
        hom_inv_id := MarkedSSet.hom_ext (Category.comp_id _)
        inv_hom_id := MarkedSSet.hom_ext (Category.comp_id _) })
      fun {x y} f ↦ MarkedSSet.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  let eUn := (coherentMarkedUnstraighteningFunctor (leftConeDiscreteLabel (Discrete Bool))).mapIso
    ((discreteMarkedPresheafFunctor (LeftConeCat (Discrete Bool))).mapIso hIsoDiag)
  let eForget := (MarkedSSet.forgetOver (simplicialLeftCone (nerve (Discrete Bool)))).mapIso eUn
  have hEquivQ : CartesianFibrationsEquivalent q (leftConeUnstraighteningProjection posM) :=
    (cartesianFibrationsEquivalent_leftConeUnstraightening_models posQuasi posQuasi_quasicategory).trans
      (.of_iso ((Over.forget _).mapIso eForget) (Over.w eForget.hom))
  -- Condition (2) holds for `posM`, hence for `q`.
  let B := (leftConeIncl (Discrete Bool)).op ⋙ posM
  have hiso : IsIso (colimit.desc B ((Cocone.precompose (𝟙 B)).obj (leftConeCocone posM))) := by
    refine ⟨colimit.ι B (op (Discrete.mk true)), ?_, ?_⟩
    · apply colimit.hom_ext
      rintro ⟨⟨bv⟩⟩
      cases bv
      · exact LeftConeDerivedComparisonExamples.isInitial_emptyMarked.hom_ext _ _
      · rw [colimit.ι_desc_assoc]
        change (𝟙 _ ≫ 𝟙 _) ≫ colimit.ι B (op (Discrete.mk true)) =
          colimit.ι B (op (Discrete.mk true)) ≫ 𝟙 _
        rw [Category.id_comp, Category.id_comp, Category.comp_id]
    · rw [colimit.ι_desc]
      exact Category.id_comp _
  have h2posM : IsCartesianEquivalence
      (leftConeRestrictionInclusion (leftConeUnstraighteningProjection posM)
        (isCartesianFibration_leftConeUnstraighteningProjection posM hposF)) :=
    (absoluteCartesianEquivalences_colimitDesc_iff_isCartesianEquivalence_leftConeRestrictionInclusion
      posM hposF B
      (fun hI₀ ↦ LeftConeDerivedComparisonExamples.discrete_projectiveCofibrant B hI₀)
      (𝟙 B) (fun _ ↦ isCartesianEquivalence_of_isIso (overPointFunctor.map (𝟙 _)))).1
      (isCartesianEquivalence_of_isIso (overPointFunctor.map _))
  have h2 : IsCartesianEquivalence (leftConeRestrictionInclusion q hq) :=
    (isCartesianEquivalence_leftConeRestrictionInclusion_iff_of_equivalent hq
      (isCartesianFibration_leftConeUnstraighteningProjection posM hposF) hEquivQ).2 h2posM
  have htfae := classifiedCartesianFibrationLimitConditions_tfae q hq χ hχ
  exact ⟨hχ, (htfae.out 2 1).1 h2, h2, (htfae.out 2 3).1 h2⟩


-- HTT Corollary 3.3.4.3 for the restriction of the moving diagram `posQuasi` to `K`: the
-- colimit `colim(χ₀)♮` (the cone-point value of `χ`) is isomorphic to `X♮` in the homotopy
-- category of `Set⁺_Δ`, via a cospan of Cartesian equivalences.
example :
    let R := discreteNaturalMarkedPresheaf posQuasi posQuasi_quasicategory
    let φ := leftConeOrdinaryAugmentation (Discrete Bool)
    let q := unstraighteningProjection φ R
    let χ := leftConeStrictNerve posQuasi posQuasi_quasicategory
    let ι := simplicialLeftConeDiagram.app (nerve (Discrete Bool))
    let χ₀ := (SSet.uliftFunctor.{1, 0}).map ι ≫ χ
    ∃ hX : ClassifiesCartesianFibration (pullback.snd q ι) χ₀,
      ClassifierLeftConeIsLimit χ ∧
      Nonempty ((MorphismProperty.Q absoluteCartesianEquivalences.{0}).obj
          (CatInfinityMarkedModel.markedValue (classifierLeftConeApex χ)) ≅
        (MorphismProperty.Q absoluteCartesianEquivalences.{0}).obj
          (natural (pullback.snd q ι) hX.1)) ∧
      ∃ (Y : MarkedSSet.{0}) (a : CatInfinityMarkedModel.markedValue (classifierLeftConeApex χ) ⟶ Y)
        (b : natural (pullback.snd q ι) hX.1 ⟶ Y),
        absoluteCartesianEquivalences a ∧ absoluteCartesianEquivalences b := by
  intro R φ q χ ι χ₀
  obtain ⟨hχ, hlim, -, -⟩ := pos_classified_limit
  have hX : ClassifiesCartesianFibration (pullback.snd q ι) χ₀ :=
    hχ.of_isPullback (IsPullback.of_hasPullback q ι)
  exact ⟨hX, hlim, nonempty_iso_classifiedColimitApex hX χ hlim (AreHomotopic.refl _),
    exists_cospan_classifiedColimitApex hX χ hlim (AreHomotopic.refl _)⟩

-- The canonical isomorphism of HTT Corollary 3.3.4.3 for the moving diagram, taking `X̄ = X̄`
-- (classified by `χ` itself), a fiber equivalence `colim(χ₀) ⟶ X̄_v`, and `m = 𝟙` on
-- `X♮ = (X̄ ×_{K◁} K)♮`: its cospan legs are the two inclusions into `X̄♮`, and it is natural in
-- `X` (here along the identity of `X♮`).
example :
    let R := discreteNaturalMarkedPresheaf posQuasi posQuasi_quasicategory
    let φ := leftConeOrdinaryAugmentation (Discrete Bool)
    let q := unstraighteningProjection φ R
    let χ := leftConeStrictNerve posQuasi posQuasi_quasicategory
    let ι := simplicialLeftConeDiagram.app (nerve (Discrete Bool))
    let v := simplicialLeftConePoint.app (nerve (Discrete Bool))
    ∃ (hχ : ClassifiesCartesianFibration q χ) (hlim : ClassifierLeftConeIsLimit χ)
      (hX : IsCartesianFibration (pullback.snd q ι))
      (f : (classifierLeftConeApex χ).1 ⟶ pullback q v)
      (hf : SimplicialMap.IsCategoricalEquivalence f)
      (hm : absoluteCartesianEquivalences (𝟙 (natural (pullback.snd q ι) hX))),
      (classifiedColimitApexIso hX χ hlim q hχ f hf (𝟙 _) hm).hom ≫
          (MorphismProperty.Q absoluteCartesianEquivalences.{0}).map
            (𝟙 _ ≫ naturalBaseChangeMap (IsPullback.of_hasPullback q ι) hχ.1) =
        (MorphismProperty.Q absoluteCartesianEquivalences.{0}).map
          (classifierLeftConeApexToFiber χ q hχ.1 f ≫
            naturalBaseChangeMap (IsPullback.of_hasPullback q v) hχ.1) ∧
      (classifiedColimitApexIso hX χ hlim q hχ f hf (𝟙 _) hm).hom ≫
          (MorphismProperty.Q absoluteCartesianEquivalences.{0}).map (𝟙 _) =
        (classifiedColimitApexIso hX χ hlim q hχ f hf (𝟙 _) hm).hom := by
  intro R φ q χ ι v
  obtain ⟨hχ, hlim, -, -⟩ := pos_classified_limit
  have hX : IsCartesianFibration (pullback.snd q ι) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q ι) hχ.1
  obtain ⟨f, hf⟩ := hχ.exists_fiber_equivalence_vertex v
  have hm : absoluteCartesianEquivalences (𝟙 (natural (pullback.snd q ι) hX)) :=
    isCartesianEquivalence_of_isIso (overPointFunctor.map (𝟙 _))
  exact ⟨hχ, hlim, hX, f, hf, hm, classifiedColimitApexIso_hom_comp hX χ hlim q hχ f hf (𝟙 _) hm,
    classifiedColimitApexIso_naturality hX hX χ hlim q hχ f hf hm hm (𝟙 _) (Category.id_comp _)⟩

end

end CatInfinityColimitTotalSpaceExamples
