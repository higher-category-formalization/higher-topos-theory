module

public import HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
public import HigherToposTheory.Chapter4.ModelCategorySmallDiagramCones
public import HigherToposTheory.Chapter4.CatInfinityModelDiagramTransfer
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel

/-!
# HTT Corollary 4.2.4.8 from the coherent-nerve cone tests

HTT Corollary 4.2.4.8 says that the coherent nerve of the bifibrant
objects of a combinatorial simplicial model category `A` admits all
small limits and colimits. The printed proof has two inputs. One is
Proposition 4.2.4.4, which represents every small diagram in the nerve
by a strict diagram. The ordinary-index form of that input is
`OriginalOrdinaryStrictModelComparison`. The other is Theorem 4.2.4.1,
which recognizes a strict homotopy (co)limit cone as a (co)limit in the
nerve.

This file states the second input as two named propositions about the
ordinary model category `A`, with no auxiliary model structure on
diagrams.

* `ProjectiveColimitNerveTest A`: a strict cocone on a projectively
  cofibrant, objectwise bifibrant diagram with bifibrant apex, whose
  map from the ordinary colimit is a weak equivalence, gives a colimit
  in the coherent nerve.
* `InjectiveLimitNerveTest A`: a strict homotopy limit cone (HTT §A.2.8)
  on an injectively fibrant, objectwise bifibrant diagram with bifibrant
  apex gives a limit in the coherent nerve.

Given these tests, the file proves the colimit and limit halves of
Corollary 4.2.4.8 for every simplicial set `K` with small simplices. It
also proves the per-ordinary-index forms, which are the shape used by the
`Cat∞` small-colimit transfer.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory.OriginalOrdinaryStrictModelComparison
open scoped Simplicial

universe u

namespace HigherToposTheory.OriginalModelSmallColimits

section Tests

variable (A : Type (u + 1)) [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- The colimit half of HTT Theorem 4.2.4.1 in the ordinary-index form used
by Corollary 4.2.4.8. A strict cocone on a projectively cofibrant diagram of
bifibrant objects, with bifibrant apex and comparison map from the ordinary
colimit a weak equivalence, is a colimit diagram in the coherent nerve of the
bifibrant objects. -/
@[expose] def ProjectiveColimitNerveTest : Prop :=
  ∀ (I : Type u) [SmallCategory I] [HasColimitsOfShape I A] (F : I ⥤ A),
    projectiveCofibrations I A ((Functor.isInitialConst I initialIsInitial).to F) →
    ∀ (h : ∀ j, IsCofibrant (F.obj j) ∧ IsFibrant (F.obj j)) (c : Cocone F)
      (hc : IsCofibrant c.pt ∧ IsFibrant c.pt),
      WeakEquivalence (colimit.desc F c) →
      IsColimitDiagram (bifibrantCoconeNerve (pointwiseBifibrantCocone h c hc))

/-- The limit half of HTT Theorem 4.2.4.1 in the ordinary-index form used by
Corollary 4.2.4.8. A strict homotopy limit cone (HTT §A.2.8) on an injectively
fibrant diagram of bifibrant objects, with bifibrant apex, is a limit diagram in
the coherent nerve of the bifibrant objects. -/
@[expose] def InjectiveLimitNerveTest : Prop :=
  ∀ (I : Type u) [SmallCategory I] [HasLimitsOfShape I A] (F : I ⥤ A),
    IsInjectivelyFibrant F →
    ∀ (h : ∀ j, IsCofibrant (F.obj j) ∧ IsFibrant (F.obj j)) (c : Cone F)
      (hc : IsCofibrant c.pt ∧ IsFibrant c.pt),
      IsHomotopyLimit c →
      IsLimitDiagram (bifibrantConeNerve (pointwiseBifibrantCone h c hc))

end Tests

section Classes

variable {I : Type u} [SmallCategory I] {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [ModelCategory (I ⥤ A)]

/-- In a model structure on diagrams with the projective fibrations and the
objectwise weak equivalences, a cofibrant diagram is projectively cofibrant. -/
theorem projectiveCofibrations_of_isCofibrant
    (hF : fibrations (I ⥤ A) = projectiveFibrations I A)
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    (F : I ⥤ A) [IsCofibrant F] :
    projectiveCofibrations I A ((Functor.isInitialConst I initialIsInitial).to F) := by
  have h := (isCofibrant_iff_of_isInitial ((Functor.isInitialConst I initialIsInitial).to F)
    (Functor.isInitialConst I initialIsInitial)).1 (inferInstance : IsCofibrant F)
  rw [cofibration_iff, ← trivialFibrations_llp] at h
  change ((fibrations (I ⥤ A) ⊓ weakEquivalences (I ⥤ A)).llp) _ at h
  rwa [hF, hW] at h

/-- In a model structure on diagrams with the injective fibrations, a fibrant
diagram is injectively fibrant. -/
theorem isInjectivelyFibrant_of_isFibrant
    (hF : fibrations (I ⥤ A) = injectiveFibrations I A) (F : I ⥤ A) [IsFibrant F] :
    IsInjectivelyFibrant F := by
  have h := (isFibrant_iff_of_isTerminal ((Functor.isTerminalConst I terminalIsTerminal).from F)
    (Functor.isTerminalConst I terminalIsTerminal)).1 (inferInstance : IsFibrant F)
  rw [fibration_iff, hF] at h
  exact h

end Classes

section Corollary

variable {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A] [IsLocallyPresentable.{u} A]

/-- The colimit half of HTT Corollary 4.2.4.8 on each ordinary small index, from
the colimit half of the Theorem 4.2.4.1 test. Every diagram on the nerve of a
small category in the coherent nerve of the bifibrant objects extends to a
colimit diagram. -/
theorem exists_ordinary_colimitDiagram_of_projectiveColimitNerveTest
    (hA : IsSimplicialModelCategory.{u} A)
    (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)
    (hTest : ProjectiveColimitNerveTest A)
    (I : Type u) [SmallCategory I]
    (d : (SSet.uliftFunctor.{u+1,u}).obj (nerve I) ⟶ modelBifibrantNerve.{u,u+1,u} A) :
    ∃ q : simplicialRightCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve I)) ⟶
        modelBifibrantNerve.{u,u+1,u} A,
      simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q := by
  let : HasLimitsOfSize.{u,u} A := hasLimitsOfSize_of_isLocallyPresentable
  let P := projectiveDiagramModelCategory I A I₀ J₀ hI₀ hJ₀
  let : ModelCategory (I ⥤ A) := P
  obtain ⟨hF, hW, hC⟩ := projectiveDiagramModelCategory_classes I₀ J₀ hI₀ hJ₀ (J := I)
  have hC' : cofibrations (I ⥤ A) ≤ injectiveCofibrations I A :=
    hC ▸ projectiveCofibrations_le_injectiveCofibrations
  exact exists_colimitDiagram_of_projective_comparisons hA hC' hF hW
    (projectiveOfSimplicialModel I₀ J₀ hI₀ hJ₀ hA hC' hF hW)
    (fun F _ _ c hc hw ↦ hTest I F (projectiveCofibrations_of_isCofibrant hF hW F) _ c hc hw) d

/-- The limit half of HTT Corollary 4.2.4.8 on each ordinary small index, from
the limit half of the Theorem 4.2.4.1 test. Every diagram on the nerve of a
small category in the coherent nerve of the bifibrant objects extends to a
limit diagram. -/
theorem exists_ordinary_limitDiagram_of_injectiveLimitNerveTest
    (hA : IsSimplicialModelCategory.{u} A)
    (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)
    (hTest : InjectiveLimitNerveTest A)
    (I : Type u) [SmallCategory I]
    (d : (SSet.uliftFunctor.{u+1,u}).obj (nerve I) ⟶ modelBifibrantNerve.{u,u+1,u} A) :
    ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve I)) ⟶
        modelBifibrantNerve.{u,u+1,u} A,
      simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q := by
  let : HasLimitsOfSize.{u,u} A := hasLimitsOfSize_of_isLocallyPresentable
  have hInjectiveLe : injectiveFibrations I A ≤ projectiveFibrations I A := by
    let P := projectiveDiagramModelCategory I A I₀ J₀ hI₀ hJ₀
    let : ModelCategory (I ⥤ A) := P
    obtain ⟨hF, hW, hC⟩ := projectiveDiagramModelCategory_classes I₀ J₀ hI₀ hJ₀ (J := I)
    rw [← hF, ← trivialCofibrations_rlp, injectiveFibrations, trivialCofibrations, hC, hW]
    exact antitone_rlp (inf_le_inf_right _ projectiveCofibrations_le_injectiveCofibrations)
  obtain ⟨M, _, _, _, _, hC, hW, hF, _, _, _⟩ :=
    exists_injectiveDiagramModelCategory I A I₀ J₀ hI₀ hJ₀
  let : ModelCategory (I ⥤ A) := M
  have hPoint : fibrations (I ⥤ A) ≤ projectiveFibrations I A := hF ▸ hInjectiveLe
  obtain ⟨N⟩ := nonempty_injectiveOfSimplicialModel.{u,u+1} hA I₀ J₀ hI₀ hJ₀ hC hF hPoint
  exact exists_limitDiagram_of_injective_comparisons hA hC hF hW hPoint N
    (fun F _ _ c hc hl ↦ hTest I F (isInjectivelyFibrant_of_isFibrant hF F) _ c hc hl) d

/-- HTT Corollary 4.2.4.8, colimit half, from the colimit half of the
Theorem 4.2.4.1 test: every diagram `K ⟶ N(A°)` on a simplicial set with
small simplices extends to a colimit diagram. -/
theorem exists_small_colimitDiagram_of_projectiveColimitNerveTest
    (hA : IsSimplicialModelCategory.{u} A)
    (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)
    (hTest : ProjectiveColimitNerveTest A)
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ modelBifibrantNerve.{u,u+1,u} A) :
    ∃ q : simplicialRightCone K ⟶ modelBifibrantNerve.{u,u+1,u} A,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q := by
  apply exists_small_colimitDiagram_of_original_projective_comparisons hA I₀ J₀ hI₀ hJ₀ _ p
  intro I _ M hC hF hW
  exact ⟨⟨projectiveOfSimplicialModel I₀ J₀ hI₀ hJ₀ hA hC hF hW⟩,
    fun F _ _ c hc hw ↦ hTest I F (projectiveCofibrations_of_isCofibrant hF hW F) _ c hc hw⟩

/-- HTT Corollary 4.2.4.8, limit half, from the limit half of the
Theorem 4.2.4.1 test: every diagram `K ⟶ N(A°)` on a simplicial set with
small simplices extends to a limit diagram. -/
theorem exists_small_limitDiagram_of_injectiveLimitNerveTest
    (hA : IsSimplicialModelCategory.{u} A)
    (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)
    (hTest : InjectiveLimitNerveTest A)
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ modelBifibrantNerve.{u,u+1,u} A) :
    ∃ q : simplicialLeftCone K ⟶ modelBifibrantNerve.{u,u+1,u} A,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q := by
  let : HasLimitsOfSize.{u,u} A := hasLimitsOfSize_of_isLocallyPresentable
  apply exists_small_limitDiagram_of_original_injective_comparisons hA I₀ J₀ hI₀ hJ₀ _ p
  intro I _ M hC hF hW hPoint
  exact ⟨nonempty_injectiveOfSimplicialModel.{u,u+1} hA I₀ J₀ hI₀ hJ₀ hC hF hPoint,
    fun F _ _ c hc hl ↦ hTest I F (isInjectivelyFibrant_of_isFibrant hF F) _ c hc hl⟩

end Corollary

section AbsoluteMarked

open MarkedSSet CatInfinityMarkedModel

set_option backward.isDefEq.respectTransparency false

noncomputable local instance : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} :=
  sharpEnrichedOrdinaryCategory

variable [ModelCategory MarkedSSet.{u}]
  (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)

include hC hW in
/-- Any model structure on marked simplicial sets with the marked cofibrations
and the absolute Cartesian equivalences has small generating sets for its
trivial fibrations and for its fibrations. -/
theorem exists_absoluteModel_generators :
    ∃ I₀ J₀ : MorphismProperty MarkedSSet.{u}, IsSmall.{u} I₀ ∧ IsSmall.{u} J₀ ∧
      I₀.rlp = trivialFibrations MarkedSSet.{u} ∧ J₀.rlp = fibrations MarkedSSet.{u} := by
  have hI : (cofibrationGenerators : MorphismProperty MarkedSSet.{u}).rlp =
      trivialFibrations MarkedSSet.{u} := by
    rw [← rlp_weakSaturation, weakSaturation_cofibrationGenerators, ← hC, cofibrations_rlp]
  have hFib : fibrations MarkedSSet.{u} =
      (MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences).rlp := by
    rw [← trivialCofibrations_rlp]
    change (HomotopicalAlgebra.cofibrations _ ⊓ weakEquivalences _).rlp = _
    rw [hC, hW]
  obtain ⟨M', _, _, hFib', _, G, hGsmall, hG⟩ := exists_absoluteMarkedModelCategory.{u}
  exact ⟨cofibrationGenerators, G, markedCofibrationGenerators_small, hGsmall, hI,
    hG.trans (hFib'.trans hFib.symm)⟩

include hC hW in
/-- The colimit half of HTT Corollary 4.2.4.8 for the absolute marked model of
`Cat∞`, on each ordinary small index, from the colimit half of the
Theorem 4.2.4.1 test for that model. This is the ordinary-index input of
`exists_small_colimitDiagram_catInfinity_of_absoluteModel`. -/
theorem exists_ordinary_colimitDiagram_absoluteModel
    (hTest : letI : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
      ProjectiveColimitNerveTest SharpEnrichment.{u})
    (I : Type u) [SmallCategory I]
    (d : (SSet.uliftFunctor.{u+1,u}).obj (nerve I) ⟶ simplicialNerveFunctor.obj simplicialModel.{u}) :
    ∃ q : simplicialRightCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve I)) ⟶
        simplicialNerveFunctor.obj simplicialModel.{u},
      simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q := by
  let : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
  let : IsLocallyPresentable.{u} SharpEnrichment.{u} := MarkedSSet.isLocallyPresentable
  obtain ⟨I₀, J₀, hI, hJ, hI₀, hJ₀⟩ := exists_absoluteModel_generators hC hW
  exact exists_ordinary_colimitDiagram_of_projectiveColimitNerveTest
    (absoluteMarked_isSimplicialModelCategory hC hW) I₀ J₀ hI₀ hJ₀ hTest I d

include hC hW in
/-- The limit half of HTT Corollary 4.2.4.8 for the absolute marked model of
`Cat∞`, on each ordinary small index, from the limit half of the
Theorem 4.2.4.1 test for that model. This is the ordinary-index input of
`exists_small_limitDiagram_catInfinity_of_absoluteModel`. -/
theorem exists_ordinary_limitDiagram_absoluteModel
    (hTest : letI : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
      InjectiveLimitNerveTest SharpEnrichment.{u})
    (I : Type u) [SmallCategory I]
    (d : (SSet.uliftFunctor.{u+1,u}).obj (nerve I) ⟶ simplicialNerveFunctor.obj simplicialModel.{u}) :
    ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve I)) ⟶
        simplicialNerveFunctor.obj simplicialModel.{u},
      simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q := by
  let : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
  let : IsLocallyPresentable.{u} SharpEnrichment.{u} := MarkedSSet.isLocallyPresentable
  obtain ⟨I₀, J₀, hI, hJ, hI₀, hJ₀⟩ := exists_absoluteModel_generators hC hW
  exact exists_ordinary_limitDiagram_of_injectiveLimitNerveTest
    (absoluteMarked_isSimplicialModelCategory hC hW) I₀ J₀ hI₀ hJ₀ hTest I d

variable (hF : ∀ X : MarkedSSet.{u}, IsFibrant X ↔ X.obj.Quasicategory ∧
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
      e ∈ X.marked ↔ Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct)

include hC hW hF in
/-- Small colimits in `Cat∞` from the colimit half of the Theorem 4.2.4.1 test
for the absolute marked model. -/
theorem exists_small_colimitDiagram_catInfinity_of_projectiveColimitNerveTest
    (hTest : letI : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
      ProjectiveColimitNerveTest SharpEnrichment.{u})
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ catInfinity.{u}) :
    ∃ q : simplicialRightCone K ⟶ catInfinity.{u},
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q :=
  exists_small_colimitDiagram_catInfinity_of_absoluteModel hC hW hF
    (exists_ordinary_colimitDiagram_absoluteModel hC hW hTest) p

include hC hW hF in
/-- Small limits in `Cat∞` from the limit half of the Theorem 4.2.4.1 test for
the absolute marked model. -/
theorem exists_small_limitDiagram_catInfinity_of_injectiveLimitNerveTest
    (hTest : letI : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
      InjectiveLimitNerveTest SharpEnrichment.{u})
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ catInfinity.{u}) :
    ∃ q : simplicialLeftCone K ⟶ catInfinity.{u},
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q :=
  exists_small_limitDiagram_catInfinity_of_absoluteModel hC hW hF
    (exists_ordinary_limitDiagram_absoluteModel hC hW hTest) p

end AbsoluteMarked

end HigherToposTheory.OriginalModelSmallColimits
