module

import HigherToposTheory.Chapter1.WeakExponentialMappingPullback
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter1.ClosedSelfEnrichment
import HigherToposTheory.Chapter1.DiscreteSpaces
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-! A nonidentity evaluation tested on the interval presentation of the point. -/

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomotopicalAlgebra
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial MonoidalClosed SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.Examples

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private abbrev S := SSet.{0}

local instance : EnrichedOrdinaryCategory S S := MonoidalClosed.enrichedOrdinaryCategorySelf S

private def homIso : (internalHom : Sᵒᵖ ⥤ S ⥤ S) ≅ eHomFunctor S S :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro A B f
    change (ihom X.unop).map f ≫ 𝟙 _ = 𝟙 _ ≫ eHomWhiskerLeft S X.unop f
    rw [Category.comp_id, Category.id_comp, enrichedOrdinaryCategorySelf_eHomWhiskerLeft])) (by
    intro X Y f
    ext A : 2
    change (pre f.unop).app A ≫ 𝟙 _ = 𝟙 _ ≫ eHomWhiskerRight S f.unop A
    rw [Category.comp_id, Category.id_comp, enrichedOrdinaryCategorySelf_eHomWhiskerRight])

private def tensorAdj : (curriedTensor S) ⊣₂ eHomFunctor S S :=
  ParametrizedAdjunction.mk'
    (fun X ↦ (ihom.adjunction X).ofNatIsoRight (homIso.app (op X))) (by
      intro X Y f K Z g
      rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_ofNatIsoRight_apply]
      change curry (f ▷ K ≫ g) ≫ 𝟙 _ = (curry g ≫ 𝟙 _) ≫ eHomWhiskerRight S f Z
      rw [Category.comp_id, Category.comp_id, enrichedOrdinaryCategorySelf_eHomWhiskerRight]
      exact (internalHomAdjunction₂ (C := S)).homEquiv_naturality_one f g)

private def rightTensorAdj (K : S) : tensorRight K ⊣ ihom K :=
  (ihom.adjunction K).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight K)

private def cotensorAdj : (curriedTensor S).flip ⊣₂ internalHom :=
  ParametrizedAdjunction.mk' rightTensorAdj (by
    intro X Y f K Z g
    change (rightTensorAdj X).homEquiv K Z (K ◁ f ≫ g) =
      (rightTensorAdj Y).homEquiv K Z g ≫ (pre f).app Z
    rw [rightTensorAdj, rightTensorAdj, Adjunction.homEquiv_ofNatIsoLeft_apply,
      Adjunction.homEquiv_ofNatIsoLeft_apply]
    change curry ((β_ X K).hom ≫ K ◁ f ≫ g) =
      curry ((β_ Y K).hom ≫ g) ≫ (pre f).app Z
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc]
    exact (curry_pre_app _ _).symm)

private theorem uncurry_comp_tensor {X Y Z P Q : S}
    (f : P ⟶ (ihom X).obj Y) (g : Q ⟶ (ihom Y).obj Z) :
    uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X P Q).inv ≫ uncurry f ▷ Q ≫ uncurry g := by
  rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq,
    ← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom, tensorHom_def_assoc,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq]
  change (α_ X P Q).inv ≫ uncurry f ▷ Q ≫ Y ◁ g ≫ (ihom.ev Y).app Z = _
  rw [← uncurry_eq]

private def cartesianTensor : SimplicialTensorCotensor (C := S) where
  tensor := curriedTensor S
  cotensor := internalHom
  tensorHom := tensorAdj
  tensorCotensor := cotensorAdj
  isIso_tensor X Y K := by
    have hu : (tensorAdj.adj X).unit.app K = curry (𝟙 (X ⊗ K)) := by
      rw [← Adjunction.homEquiv_id]
      change (((ihom.adjunction X).ofNatIsoRight (homIso.app (op X))).homEquiv K _ (𝟙 _)) = _
      rw [Adjunction.homEquiv_ofNatIsoRight_apply]
      change curry (𝟙 (X ⊗ K)) ≫ 𝟙 _ = _
      exact Category.comp_id _
    rw [hu]
    change IsIso (curry ((curry (𝟙 (X ⊗ K)) ⊗ₘ 𝟙 _) ≫
      MonoidalClosed.comp X (X ⊗ K) Y))
    have he : (curry ((curry (𝟙 (X ⊗ K)) ⊗ₘ 𝟙 _) ≫ MonoidalClosed.comp X (X ⊗ K) Y)) =
        (selfEnrichmentTensorIso X K).hom.app Y := by
      apply uncurry_injective (A := K)
      apply uncurry_injective (A := X)
      rw [uncurry_curry, uncurry_comp_tensor, uncurry_curry, MonoidalCategory.id_whiskerRight,
        Category.id_comp]
      simpa only [Category.id_comp] using
        (selfEnrichmentTensorIso_uncurry (x := X) (a := K) (𝟙 ((ihom (X ⊗ K)).obj Y))).symm
    rw [he]
    infer_instance
  isIso_cotensor X Y K := by
    let h := (ihom X).obj ((ihom K).obj Y)
    let R := (ihom K).obj Y
    let g : K ⟶ (ihom R).obj Y := tensorAdj.homEquiv ((cotensorAdj.adj K).counit.app Y)
    let e := selfEnrichmentCotensorIso (rightTensorAdj K) Y
    change IsIso (curry ((β_ K h).hom ≫ h ◁ g ≫ MonoidalClosed.comp X R Y))
    have he : curry ((β_ K h).hom ≫ h ◁ g ≫ MonoidalClosed.comp X R Y) =
        e.hom.app (op X) := by
      apply ((rightTensorAdj K).homEquiv h ((ihom X).obj Y)).symm.injective
      apply uncurry_injective (A := X)
      have hh := selfEnrichmentCotensorIso_uncurry (rightTensorAdj K)
        (𝟙 h : h ⟶ (ihom X).obj ((ihom K).obj Y))
      rw [Category.id_comp] at hh
      rw [hh]
      have hg : uncurry g = (rightTensorAdj K).counit.app Y := by
        change uncurry (((ihom.adjunction R).ofNatIsoRight (homIso.app (op R))).homEquiv K Y
          ((rightTensorAdj K).counit.app Y)) = _
        rw [Adjunction.homEquiv_ofNatIsoRight_apply]
        change uncurry (curry ((rightTensorAdj K).counit.app Y) ≫ 𝟙 _) = _
        rw [Category.comp_id, uncurry_curry]
      rw [rightTensorAdj, Adjunction.homEquiv_ofNatIsoLeft_symm_apply]
      change uncurry ((β_ K h).inv ≫
        uncurry (curry ((β_ K h).hom ≫ h ◁ g ≫ MonoidalClosed.comp X R Y))) = _
      rw [uncurry_curry, Iso.inv_hom_id_assoc, ← id_tensorHom, uncurry_comp_tensor, hg]
      change _ = (α_ X h K).inv ≫ ((rightTensorAdj K).homEquiv _ _).symm (uncurry (𝟙 h))
      rw [Adjunction.homEquiv_counit]
      rfl
    rw [he]
    infer_instance


private theorem cartesianCompatible : cartesianTensor.IsModelCompatible := by
  constructor
  · intro A B K L i j hi hj
    let : Mono i := (modelCategoryQuillen.cofibration_iff _).1 hi
    let : Mono j := hj
    let e₁ : Arrow.mk i ≅ Arrow.mk (Subcomplex.range i).ι :=
      Arrow.isoMk (asIso (Subfunctor.toRange i)) (Iso.refl _) (by
        change Subfunctor.toRange i ≫ (Subcomplex.range i).ι = i ≫ 𝟙 _
        rw [Category.comp_id, Subfunctor.toRange_ι])
    let e₂ : Arrow.mk j ≅ Arrow.mk (Subcomplex.range j).ι :=
      Arrow.isoMk (asIso (Subfunctor.toRange j)) (Iso.refl _) (by
        change Subfunctor.toRange j ≫ (Subcomplex.range j).ι = j ≫ 𝟙 _
        rw [Category.comp_id, Subfunctor.toRange_ι])
    let e := ((MonoidalCategory.Arrow.pushoutProduct.mapIso e₁).app (Arrow.mk j)) ≪≫
      (MonoidalCategory.Arrow.pushoutProduct.obj _).mapIso e₂ ≪≫
      (Subcomplex.unionProd.ιIso (Subcomplex.range i) (Subcomplex.range j)).symm
    exact (modelCategoryQuillen.cofibration_iff _).2
      (((monomorphisms S).arrow_mk_iso_iff e).2 inferInstance)
  · intro A B K L i j hi hj hw
    have : Mono i := (modelCategoryQuillen.cofibration_iff _).1 hi
    let F := PushoutObjObj.ofHasPushout (curriedTensor S) i j
    have hF : anodyneExtensions F.ι := by
      rcases hw with hi' | hj'
      · have hi'' := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences i).2
          ⟨inferInstance, (weakEquivalence_iff i).1 hi'⟩
        exact anodyneExtensions_pushoutObjObjι' F hi''
      · exact anodyneExtensions_pushoutObjObjι F hj'
    obtain ⟨hm, hw⟩ := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences F.ι).1 hF
    exact (mem_trivialCofibrations_iff _).2 ⟨(modelCategoryQuillen.cofibration_iff F.ι).2 hm,
      (weakEquivalence_iff F.ι).2 hw⟩

private abbrev point : S := Δ[0]
private abbrev interval : S := Δ[1]
private abbrev colors : S := (discreteKan Bool).obj
private abbrev collapse : interval ⟶ point := stdSimplex.isTerminalObj₀.from _
private abbrev presentation : interval ⟶ point ⨯ point := prod.lift collapse collapse

private def dropPoint (A : S) : A ⨯ point ≅ A :=
  { hom := prod.fst
    inv := prod.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
    hom_inv_id := by
      apply prod.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    inv_hom_id := prod.lift_fst _ _ }

private abbrev flipColors : colors ⟶ colors := (discreteKanFunctor.map (↾Bool.not)).hom

private theorem flipColors_involution : flipColors ≫ flipColors = 𝟙 colors := by
  ext n x
  change (!(!x)) = x
  cases x <;> rfl

private instance : IsIso flipColors := ⟨flipColors, flipColors_involution, flipColors_involution⟩

private def span : StandardWeakExponentialSpan colors point colors where
  P := colors ⨯ point
  projection := 𝟙 _
  evaluation := (dropPoint colors).hom ≫ flipColors
  fibrantX := (discreteKan Bool).property
  fibrantY := (isFibrant_iff_of_isTerminal (𝟙 point) stdSimplex.isTerminalObj₀).2 inferInstance
  fibrantZ := (discreteKan Bool).property
  trivialProjection := (mem_trivialFibrations_iff _).2 ⟨inferInstance, inferInstance⟩

/-- The supplied test map identifies the two distinct endpoints of the interval. -/
example : ¬ Mono presentation := by
  intro h
  have eq : stdSimplex.δ (0 : Fin 2) = stdSimplex.δ (1 : Fin 2) := by
    apply (cancel_mono presentation).1
    apply prod.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₀ := congrArg (stdSimplex.obj₀Equiv ∘ SSet.yonedaEquiv) eq
  rw [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const,
    Function.comp_apply, Function.comp_apply, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h₀
  exact (by decide : (1 : Fin 2) ≠ 0) h₀

private theorem presentation_product :
    PresentsHomotopyProduct (presentation ≫ prod.fst) (presentation ≫ prod.snd) := by
  let := span.fibrantY
  apply (presentsHomotopyProduct_iff_weakEquivalence _ _).2
  have : WeakEquivalence collapse := (weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_stdSimplex collapse)
  have : IsIso (prod.fst : point ⨯ point ⟶ point) := (dropPoint point).isIso_hom
  have e : prod.lift (presentation ≫ prod.fst) (presentation ≫ prod.snd) ≫
      (prod.fst : point ⨯ point ⟶ point) = collapse := by simp
  exact weakEquivalence_of_postcomp_of_fac e

private theorem interval_cofibrant : IsCofibrant interval :=
  (modelCategoryQuillen.cofibration_iff _).2 inferInstance

private theorem point_cofibrant : IsCofibrant point :=
  (modelCategoryQuillen.cofibration_iff _).2 inferInstance


private theorem colimitTrivialCofibration {J : Type} [PartialOrder J]
    {A B : J ⥤ S} (f : A ⟶ B) :
    letI := projectiveKanQuillenModelCategory J
    trivialCofibrations (J ⥤ S) f → WeakEquivalence (colimMap f) := by
  let := projectiveKanQuillenModelCategory J
  intro h
  have hc : trivialCofibrations S (colimMap f) := by
    rw [← fibrations_llp]
    intro X Y p hp
    apply (colimConstAdj (J := J) (C := S)).hasLiftingProperty_iff f p |>.2
    rw [← fibrations_llp] at h
    apply h
    rw [projectiveKanQuillenModelCategory_fibrations]
    exact fun _ ↦ hp
  exact (mem_trivialCofibrations_iff _).1 hc |>.2

local instance : IsLocallyPresentable.{0} S := by
  let : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

private theorem pointHom_ext (D : (weakEquivalences S).Localization)
    (f g : D ⟶ (weakEquivalences S).Q.obj point) : f = g := by
  let Q := (weakEquivalences S).Q
  let A := Q.objPreimage D
  let e := Q.objObjPreimageIso D
  let : IsFibrant point := span.fibrantY
  let : IsCofibrant A := (modelCategoryQuillen.cofibration_iff _).2 inferInstance
  apply (cancel_epi e.hom).1
  obtain ⟨f', hf'⟩ := map_surjective_of_isLocalization Q A point (e.hom ≫ f)
  obtain ⟨g', hg'⟩ := map_surjective_of_isLocalization Q A point (e.hom ≫ g)
  rw [← hf', ← hg', stdSimplex.isTerminalObj₀.hom_ext f' g']

private theorem point_preservesHomotopyColimits : MultiplicationPreservesHomotopyColimits point := by
  intro J _ F F' hF hF' a b ha
  let := projectiveKanQuillenModelCategory J
  have : IsCofibrant F := (cofibration_iff _).2 (by
    rw [projectiveKanQuillenModelCategory_cofibrations]
    exact hF)
  have : IsCofibrant F' := (cofibration_iff _).2 (by
    rw [projectiveKanQuillenModelCategory_cofibrations]
    exact hF')
  have : WeakEquivalence a := (weakEquivalence_iff _).2 (by
    rw [projectiveKanQuillenModelCategory_weakEquivalences]
    intro j
    have hw := (weakEquivalences S).comp_mem (prod.lift (a.app j) (b.app j))
      (dropPoint (F.obj j)).hom ((weakEquivalence_iff _).1 (ha j))
      ((weakEquivalences S).of_isIso (dropPoint (F.obj j)).hom)
    change weakEquivalences S (prod.lift (a.app j) (b.app j) ≫ prod.fst) at hw
    simpa only [prod.lift_fst] using hw)
  let D := Classical.choice (inferInstance : Nonempty (CofibrantBrownFactorization a))
  have : Cofibration D.i := (cofibration_iff _).2 D.hi
  have : WeakEquivalence (colim.map D.i) :=
    colimitTrivialCofibration D.i (mem_trivialCofibrations D.i)
  have : WeakEquivalence (colim.map D.s) :=
    colimitTrivialCofibration D.s (mem_trivialCofibrations D.s)
  have : WeakEquivalence (colim.map D.p) := weakEquivalence_of_precomp_of_fac
    (fg := 𝟙 (colim.obj F)) (by rw [← colim.map_comp, D.s_p, colim.map_id])
  have : WeakEquivalence (colimMap a) := by
    change WeakEquivalence (colim.map a)
    rw [← D.fac, colim.map_comp]
    infer_instance
  rw [presentsHomotopyProduct_iff]
  intro D
  let Q := (weakEquivalences S).Q
  have hi := (weakEquivalence_iff_localization_isIso (colimMap a)).1 inferInstance
  let e := Iso.homCongr (Iso.refl D) (asIso (Q.map (colimMap a)))
  refine ⟨fun f g h ↦ e.injective ?_, ?_⟩
  · simpa [e, Iso.homCongr, Q] using congrArg Prod.fst h
  · rintro ⟨f, g⟩
    refine ⟨e.symm f, Prod.ext ?_ (pointHom_ext _ _ _)⟩
    exact (Category.id_comp _).symm.trans (e.apply_symm_apply f)

private theorem span_weakExponential : span.IsWeakExponential := by
  intro W V a b hp
  let Q := (weakEquivalences S).Q
  have hi : IsIso (Q.map a) := by
    apply isIso_of_yoneda_map_bijective
    intro D
    have h := (presentsHomotopyProduct_iff a b).1 hp D
    refine ⟨fun f g e ↦ h.1 (Prod.ext e (pointHom_ext _ _ _)), ?_⟩
    intro f
    obtain ⟨k, hk⟩ := h.2 (f, f ≫ Q.map (stdSimplex.isTerminalObj₀.from W))
    exact ⟨k, congrArg Prod.fst hk⟩
  have eq (f : Q.obj W ⟶ Q.obj colors) :
      span.localizedEvaluation a b f = Q.map a ≫ f ≫ Q.map flipColors := by
    let e := asIso (Q.map (dropPoint colors).hom)
    rw [span.localizedEvaluation_of_lift a b f ((Q.map a ≫ f) ≫ e.inv) ?_ ?_]
    · change _ ≫ Q.map ((dropPoint colors).hom ≫ flipColors) = _
      rw [Q.map_comp]
      change ((Q.map a ≫ f) ≫ e.inv) ≫ e.hom ≫ _ = _
      rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
    · change _ ≫ Q.map (𝟙 _) ≫ e.hom = _
      simp [Q, Category.assoc]
    · exact pointHom_ext _ _ _
  let e : (Q.obj W ⟶ Q.obj colors) ≃ (Q.obj V ⟶ Q.obj colors) :=
    Iso.homCongr (asIso (Q.map a)).symm (asIso (Q.map flipColors))
  simpa only [funext eq] using (show Function.Bijective (fun f ↦ Q.map a ≫ f ≫ Q.map flipColors)
    from e.bijective)

private theorem generatingCofibrations :
    modelCategoryQuillen.I.rlp = trivialFibrations S := by
  rw [← rlp_monomorphisms, ← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq]

/-- Both sides of A.3.6.10 hold for the color swap. The strict test presentation
is the interval collapsed to the product of two points. -/
example : span.IsWeakExponential ∧
    (span.mappingPullback cartesianTensor presentation).KanComplex ∧
    HasSimplicialHomotopyInverse (span.mappingPullbackComparison cartesianTensor presentation) := by
  let := point_cofibrant
  let := interval_cofibrant
  let : IsSmall.{0} modelCategoryQuillen.I := isSmall_ofHoms _
  let h := span.isWeakExponential_iff_mappingPullback modelCategoryQuillen.I modelCategoryQuillen.J
    generatingCofibrations modelCategoryQuillen.fibrations_eq.symm cartesianTensor
    cartesianCompatible point_preservesHomotopyColimits
  exact ⟨span_weakExponential, span.mappingPullback_kanComplex cartesianTensor cartesianCompatible
    presentation, h.1 span_weakExponential presentation presentation_product⟩


private abbrev leftLeg := StandardWeakExponentialSpan.mappingProductLeg
  (Z := colors) cartesianTensor presentation

private abbrev rightLeg := ((eHomFunctor S S).obj (op interval)).map span.projection

private def falseVertex : point ⟶ span.mappingPullback cartesianTensor presentation :=
  let f : point ⟶ (ihom point).obj colors :=
    cartesianTensor.tensorHom.homEquiv ((cartesianTensor.tensorPointIso point).hom ≫ SSet.const (false : colors _⦋0⦌))
  pullback.lift f (f ≫ leftLeg) (by
    have h : rightLeg = 𝟙 _ := ((eHomFunctor S S).obj (op interval)).map_id _
    exact ((congrArg (fun k ↦ (f ≫ leftLeg) ≫ k) h).trans (Category.comp_id _)).symm)

/-- The strict comparison evaluates the false vertex to true at both
endpoints of the supplied interval. -/
example (i : Fin 2) :
    stdSimplex.δ i ≫ (cartesianTensor.tensorPointIso interval).inv ≫
      cartesianTensor.tensorHom.homEquiv.symm
        (falseVertex ≫ span.mappingPullbackComparison cartesianTensor presentation) =
      (SSet.const (true : colors _⦋0⦌) : point ⟶ colors) := by
  let f : point ⟶ (ihom point).obj colors :=
    cartesianTensor.tensorHom.homEquiv ((cartesianTensor.tensorPointIso point).hom ≫ SSet.const (false : colors _⦋0⦌))
  change stdSimplex.δ i ≫ (cartesianTensor.tensorPointIso interval).inv ≫
    cartesianTensor.tensorHom.homEquiv.symm
      (pullback.lift f (f ≫ leftLeg) _ ≫ pullback.snd leftLeg rightLeg ≫
        ((eHomFunctor S S).obj (op interval)).map span.evaluation) = _
  rw [← Category.assoc (pullback.lift _ _ _) (pullback.snd _ _) _, pullback.lift_snd,
    cartesianTensor.tensorHom.homEquiv_symm_naturality_three,
    StandardWeakExponentialSpan.mappingProductLeg_homEquiv_symm]
  change _ ≫ _ ≫
    prod.lift (tensorProductFst cartesianTensor presentation point ≫
      cartesianTensor.tensorHom.homEquiv.symm f) (tensorProductSnd cartesianTensor presentation point) ≫
      (prod.fst ≫ flipColors) = _
  rw [prod.lift_fst_assoc]
  change _ ≫ _ ≫ (cartesianTensor.tensor.map (presentation ≫ prod.fst)).app point ≫
    cartesianTensor.tensorHom.homEquiv.symm f ≫ flipColors = _
  rw [prod.lift_fst, ← Category.assoc (cartesianTensor.tensorPointIso interval).inv,
    cartesianTensor.tensorPointIso_inv_naturality, Category.assoc]
  have hf : cartesianTensor.tensorHom.homEquiv.symm f =
      (cartesianTensor.tensorPointIso point).hom ≫ SSet.const (false : colors _⦋0⦌) :=
    Equiv.symm_apply_apply _ _
  simp only [hf, SSet.comp_const, SSet.const_comp]
  rfl

end

end HigherToposTheory.Examples
