module

public import HigherToposTheory.Chapter1.WeakExponentials
public import HigherToposTheory.Chapter1.HomotopyColimitMultiplicationInvariance
import all HigherToposTheory.Chapter1.WeakExponentialMappingPullback

/-!
# HTT Proposition A.3.6.10 under the homotopy-invariant product condition

[HTT Proposition A.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=918),
printed p. 900. The proof of A.3.6.10 uses condition (∗) of Definition A.3.6.5 only to see
that the tensor comparisons `W' ⊗ K → (W ⊗ K) × Y` present homotopy products for every
simplicial set `K`. The homotopy-invariant form of (∗)
(`HomotopyProductPreservesHomotopyColimits`) suffices for this, and it is invariant under
Quillen equivalences, unlike (∗) itself (HTT Remark A.3.6.7, corrected). This is the form
needed after the change of model in the proof of HTT Proposition A.3.6.15.
-/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomotopicalAlgebra
open MorphismProperty Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

universe s v u

noncomputable section

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [EnrichedOrdinaryCategory SSet.{s} C] [IsLocallyPresentable.{s} C]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

open scoped SSet.modelCategoryQuillen

attribute [local instance] kanQuillenModelCategory

open StandardWeakExponentialSpan

/-- The tensor comparisons present homotopy products on a colimit of a projectively
cofibrant poset diagram of parameters, given the homotopy-invariant product condition. -/
theorem colimit_tensorProduct_of_homotopyProduct {J : Type s} [PartialOrder J]
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    {W V Y : C} [IsCofibrant W] [IsCofibrant V] (q : V ⟶ W ⨯ Y)
    (hY : HomotopyProductPreservesHomotopyColimits.{s} Y)
    (F : J ⥤ SSet.{s}) (hF : ProjectivelyCofibrant F)
    (hobj : ∀ j, PresentsHomotopyProduct (tensorProductFst T q (F.obj j))
      (tensorProductSnd T q (F.obj j))) :
    PresentsHomotopyProduct (tensorProductFst T q (colimit F))
      (tensorProductSnd T q (colimit F)) := by
  let A := F ⋙ T.tensor.obj W
  let B := F ⋙ T.tensor.obj V
  let a : B ⟶ A := whiskerLeft F (T.tensor.map (q ≫ prod.fst))
  let b : B ⟶ (Functor.const J).obj Y :=
    { app := fun j ↦ tensorProductSnd T q (F.obj j)
      naturality := fun j k f ↦ by
        change (T.tensor.obj V).map (F.map f) ≫
          tensorProjection T V (F.obj k) ≫ q ≫ prod.snd = _ ≫ 𝟙 Y
        rw [← Category.assoc, tensorProjection_naturality, Category.comp_id] }
  have hB : PresentsHomotopyProduct (colimMap a) (colimitToConstant B b) :=
    hY J A B (tensorDiagram_projectivelyCofibrant T hT W hF)
      (tensorDiagram_projectivelyCofibrant T hT V hF) a b hobj
  let eV := preservesColimitIso (T.tensor.obj V) F
  let eW := preservesColimitIso (T.tensor.obj W) F
  refine (presentsHomotopyProduct_congr eV.inv eW.inv ?_ ?_).1 hB
  · apply colimit.hom_ext
    intro j
    rw [ι_preservesColimitIso_inv_assoc, ι_colimMap_assoc, ι_preservesColimitIso_inv]
    exact (T.tensor.map (q ≫ prod.fst)).naturality (colimit.ι F j)
  · apply colimit.hom_ext
    intro j
    rw [ι_preservesColimitIso_inv_assoc]
    change (T.tensor.obj V).map (colimit.ι F j) ≫
      tensorProjection T V (colimit F) ≫ q ≫ prod.snd = _
    rw [← Category.assoc, tensorProjection_naturality]
    exact (colimit.ι_desc ⟨Y, b⟩ j).symm

/-- The tensor comparison `W' ⊗ K → (W ⊗ K) × Y` presents a homotopy product for every
simplicial set `K`, under the homotopy-invariant product condition for `Y` (A.3.6.9). -/
theorem tensorProduct_presentsHomotopyProduct_of_homotopyProduct
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    {W V Y : C} [IsCofibrant W] [IsCofibrant V] (q : V ⟶ W ⨯ Y)
    (hq : PresentsHomotopyProduct (q ≫ prod.fst) (q ≫ prod.snd))
    (hY : HomotopyProductPreservesHomotopyColimits.{s} Y) (K : SSet.{s}) :
    PresentsHomotopyProduct (tensorProductFst T q K) (tensorProductSnd T q K) := by
  let S := fun L : SSet.{s} ↦
    PresentsHomotopyProduct (tensorProductFst T q L) (tensorProductSnd T q L)
  refine simplicialSet_mem_of_projectivePosetColimits S ?_ ?_ ?_ K
  · refine (presentsHomotopyProduct_congr (T.tensorPointIso V).hom (T.tensorPointIso W).hom
      (tensorPointIso_hom_naturality T (q ≫ prod.fst)).symm ?_).2 hq
    simp [tensorProductSnd, tensorProjection]
  · intro A B f hf
    have := T.weakEquivalence_tensorParameter hT.1 (X := V)
      (T.weakEquivalence_simplexProjection hT V) f hf
    have := T.weakEquivalence_tensorParameter hT.1 (X := W)
      (T.weakEquivalence_simplexProjection hT W) f hf
    apply presentsHomotopyProduct_congr ((T.tensor.obj V).map f) ((T.tensor.obj W).map f)
    · exact (T.tensor.map (q ≫ prod.fst)).naturality f
    · rw [tensorProductSnd, tensorProductSnd, ← Category.assoc, tensorProjection_naturality]
  · intro J _ F hF hobj
    let := projectiveKanQuillenModelCategory J
    apply colimit_tensorProduct_of_homotopyProduct T hT q hY F _ hobj
    change projectiveCofibrations J SSet (initial.to F)
    rw [← projectiveKanQuillenModelCategory_cofibrations J]
    exact (cofibration_iff _).1 hF

namespace StandardWeakExponentialSpan

variable {X Y Z : C} (E : StandardWeakExponentialSpan X Y Z)

/-- **HTT Proposition A.3.6.10, homotopy-invariant form.** A standard span is a weak
exponential exactly when the strict mapping-space pullback comparison is a homotopy
equivalence for every cofibrant homotopy-product presentation, assuming only that homotopy
products with `Y` preserve homotopy colimits. -/
theorem isWeakExponential_iff_mappingPullback_of_homotopyProduct
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    (hY : HomotopyProductPreservesHomotopyColimits.{s} Y) :
    E.IsWeakExponential ↔
      ∀ ⦃W V : C⦄ [IsCofibrant W] [IsCofibrant V] (q : V ⟶ W ⨯ Y),
        PresentsHomotopyProduct (q ≫ prod.fst) (q ≫ prod.snd) →
        HasSimplicialHomotopyInverse (E.mappingPullbackComparison T q) := by
  refine ⟨?_, E.isWeakExponential_of_mappingPullback T hT⟩
  intro h W V _ _ q hq
  let := E.fibrantX
  let := E.fibrantY
  let := mappingFibrant T hT V X
  let := E.mappingPullback_kanComplex T hT q
  apply (homotopyInverse_iff_iso _).2
  apply isIso_of_yoneda_map_bijective
  intro D
  let K := (Q[SSet.{s}]).objPreimage D
  let e := (Q[SSet.{s}]).objObjPreimageIso D
  let f := (Q[SSet.{s}]).map (E.mappingPullbackComparison T q)
  have hb : Function.Bijective (fun g : (Q[SSet.{s}]).obj K ⟶ _ ↦ g ≫ f) :=
    (E.map_comparison_bijective_iff T hT q K).2
      (h _ _ (tensorProduct_presentsHomotopyProduct_of_homotopyProduct T hT q hq hY K))
  let pre := fun A : (weakEquivalences SSet.{s}).Localization ↦ Iso.homCongr e.symm (Iso.refl A)
  have eq : (fun g : D ⟶ _ ↦ g ≫ f) = (pre _).symm ∘ (fun g ↦ g ≫ f) ∘ pre _ := by
    funext g
    simp [pre, Iso.homCongr]
  change Function.Bijective (fun g : D ⟶ _ ↦ g ≫ f)
  rw [eq]
  exact ((Equiv.bijective _).comp hb).comp (Equiv.bijective _)

/-- **HTT Proposition A.3.6.10** for Definition A.3.6.1, under the homotopy-invariant
product condition for `Y`. -/
theorem exhibitsWeakExponential_iff_mappingPullback_of_homotopyProduct
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    (hY : HomotopyProductPreservesHomotopyColimits.{s} Y) :
    ExhibitsWeakExponential E.projection E.evaluation ↔
      ∀ ⦃W V : C⦄ [IsCofibrant W] [IsCofibrant V] (q : V ⟶ W ⨯ Y),
        PresentsHomotopyProduct (q ≫ prod.fst) (q ≫ prod.snd) →
        HasSimplicialHomotopyInverse (E.mappingPullbackComparison T q) :=
  E.exhibitsWeakExponential_iff_isWeakExponential.trans
    (E.isWeakExponential_iff_mappingPullback_of_homotopyProduct T hT hY)

end StandardWeakExponentialSpan

end

end HigherToposTheory
