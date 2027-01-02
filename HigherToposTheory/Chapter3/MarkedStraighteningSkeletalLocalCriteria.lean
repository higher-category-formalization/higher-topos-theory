module

public import HigherToposTheory.Chapter3.MarkedCartesianModel
public import HigherToposTheory.Chapter3.MarkedAbsoluteProjectiveModelTransport
public import HigherToposTheory.Chapter3.MarkedStraighteningSimplexModelAssembly
public import HigherToposTheory.Chapter3.MarkedStraighteningSkeletalBases
public import HigherToposTheory.Chapter3.MarkedSharpSequentialLimitDescent
import all HigherToposTheory.Chapter3.MarkedSharpSequentialLimitDescent
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentModelData
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentDescent
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinedTowers
import all HigherToposTheory.Chapter3.MarkedStraighteningSkeletalBases
import all HigherToposTheory.Chapter3.MarkedUnstraighteningSharpCounitDetection
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedMappingSimplexFinalVertex
import all HigherToposTheory.Chapter3.MarkedPresentability
import all HigherToposTheory.Chapter1.CoherentRealization
import HigherToposTheory.Chapter1.SimplicialCategoryCoproducts
import all HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension
import all HigherToposTheory.Chapter3.MarkedStraighteningSimplexEquivalence
import all HigherToposTheory.Chapter3.CartesianSliceBaseChangeQuillenEquivalence
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter3.MarkedPushoutFibrantGeneralSpan
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Original marked straightening on skeletal attachments

The local comparison uses the original Cartesian slice and original enriched projective
model structures. Its finite attachment step uses the sharp comparison on the
literal pushout of bases.
-/

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private abbrev OriginalDiagram (S : SSet.{u}) :=
  MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

private theorem allCofibrant_of_originalSliceClasses {S : SSet.{u}}
    [ModelCategory (MarkedSSetOver S)]
    (hC : cofibrations (MarkedSSetOver S) = cofibrationsOver S) (X : MarkedSSetOver S) :
    IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff, hC]
  change Mono (initial.to X).left.hom
  let h := (initialIsInitial.isInitialObj (Over.forget (sharp.obj S))).isInitialObj MarkedSSet.forget
  exact h.mono_from (initial.to X).left.hom

/-- The terminal Cartesian slice supplies the absolute model, including its small
generating family. -/
private theorem exists_originalAbsoluteModel :
    ∃ M : ModelCategory MarkedSSet.{u}, letI := M
      cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations ∧
      weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences ∧
      fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp ∧
      ∃ (J : MorphismProperty MarkedSSet.{u}) (_ : IsSmall.{u} J),
        J.rlp = fibrations MarkedSSet.{u} := by
  obtain ⟨M, _, hC, hW, _, J, hSmall, hJ⟩ :=
    exists_cartesianModelCategory (Δ[0] : SSet.{u})
  let := M
  let := hSmall
  obtain ⟨N, hNC, hNW, K, hKSmall, hK⟩ :=
    exists_absoluteMarkedModelCategory_of_pointSlice hC hW J hJ
  let := N
  refine ⟨N, hNC, hNW, ?_, K, hKSmall, hK⟩
  rw [← hNC, ← hNW, inf_comm]
  exact (trivialCofibrations_rlp (C := MarkedSSet.{u})).symm

/-- The original local models exist for every base independently of the
weak-equivalence criterion. -/
private theorem nonempty_markedOriginalSharpModels (S : SSet.{u}) :
    Nonempty (MarkedOriginalSharpModels S) := by
  obtain ⟨P, _, hPC, hPW, _, J, hSmall, hJ⟩ :=
    exists_cartesianModelCategory (Δ[0] : SSet.{u})
  let := P
  let := hSmall
  let : IsLocallyPresentable.{u} MarkedSSet.{u} := MarkedSSet.isLocallyPresentable
  obtain ⟨M, hMC, hMW, hMF⟩ :=
    exists_projectiveMarkedDiagramModelCategory_of_pointSlice hPC hPW J hJ (coherentRealization.obj S)
  obtain ⟨N, _, hNC, hNW, _, _⟩ := exists_cartesianModelCategory S
  let := M
  let := N
  exact ⟨⟨N, M, coherentMarkedStraightening_isQuillenAdjunction (𝟙 _) hNC hNW hMC hMF,
    hNC, hNW, hMC, hMW, hMF, allCofibrant_of_originalSliceClasses hNC⟩⟩

/-- The transpose criterion depends only on the original weak classes and
the projective fibrant objects. -/
private theorem markedOriginalCriterion_independent {S : SSet.{u}}
    (M N : MarkedOriginalSharpModels S) (h : M.Criterion) : N.Criterion := by
  let := N.slice
  let := N.projective
  intro X F _ _ f
  let g := ((markedAdj (S := S)).homEquiv X F).symm f
  have hF : projectiveFibrations (coherentRealization.obj S) (terminal.from F) :=
    N.projective_fibrations ▸ mem_fibrations (terminal.from F)
  have h' : cartesianEquivalences S f ↔ projectiveWeakEquivalences (coherentRealization.obj S) g := by
    let := M.slice
    let := M.projective
    let := M.slice_allCofibrant X
    let : IsFibrant F := (isFibrant_iff _).2 ((fibration_iff _).2 (M.projective_fibrations.symm ▸ hF))
    have he := h X F f
    change WeakEquivalence f ↔ WeakEquivalence g at he
    rwa [weakEquivalence_iff, weakEquivalence_iff, M.slice_weak, M.projective_weak] at he
  change WeakEquivalence f ↔ WeakEquivalence g
  rwa [weakEquivalence_iff, weakEquivalence_iff, N.slice_weak, N.projective_weak]

/-- The criterion over a standard simplex holds for any of the original
model witnesses. -/
private theorem markedOriginalCriterion_simplex (n : ℕ)
    (M : MarkedOriginalSharpModels (Δ[n] : SSet.{u})) : M.Criterion := by
  obtain ⟨N, hC, hW, _, _⟩ := exists_originalAbsoluteModel.{u}
  let := N
  let := M.slice
  let := M.projective
  apply coherentMarkedStraightening_simplex_weakEquivalenceCriterion hC hW n
    M.slice_weak M.projective_fibrations _ M.adjunction
  intro F G f
  rw [weakEquivalence_iff, M.projective_weak]
  rfl

/-- At the initial base the marked slice has only initial objects and the
realized diagram has no labels. -/
private theorem markedOriginalCriterion_initial {S : SSet.{u}} (hS : IsInitial S)
    (M : MarkedOriginalSharpModels S) : M.Criterion := by
  let := M.slice
  let := M.projective
  have hEmpty : IsEmpty (S _⦋0⦌) := by
    rw [← Types.initial_iff_empty]
    exact ⟨hS.isInitialObj ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))⟩
  have hSlice (X : MarkedSSetOver S) : IsInitial X.left :=
    isInitialMarkedOfNoVertices X.left ⟨fun v ↦ hEmpty.false (X.hom.hom.app _ v)⟩
  have hLabels : IsEmpty (coherentRealization.obj S) :=
    ⟨fun b ↦ hEmpty.false (coherentRealizationObjectsIso.hom.app S b)⟩
  intro X F _ _ f
  constructor
  · intro _
    rw [weakEquivalence_iff, M.projective_weak]
    intro b
    exact hLabels.elim b
  · intro _
    let : IsIso f.left := isIso_of_isInitial (hSlice X) (hSlice _) _
    have : IsIso ((Over.forget (sharp.obj S)).map f) := inferInstanceAs (IsIso f.left)
    let : IsIso f := isIso_of_reflects_iso f (Over.forget (sharp.obj S))
    infer_instance

section Coproduct

variable {I : Type u} {U : I → SSet.{u}}
  (c : Cofan U) (hc : IsColimit c)

private abbrev sliceSummand (X : MarkedSSetOver c.pt) (i : I) :=
  (Over.pullback (sharp.map (c.inj i))).obj X

private abbrev sliceSummandι (X : MarkedSSetOver c.pt) (i : I) :
    (Over.map (sharp.map (c.inj i))).obj (sliceSummand c X i) ⟶ X :=
  (Over.mapPullbackAdj (sharp.map (c.inj i))).counit.app X

/-- A marked object over the coproduct is the coproduct of the actual marked
pullbacks, pushed forward to the original slice. -/
private def sliceSummands_isColimit (X : MarkedSSetOver c.pt) :
    IsColimit (Cofan.mk X (sliceSummandι c X)) := by
  apply isColimitOfReflects (Over.forget (sharp.obj c.pt))
  let d : Cofan (fun i ↦ (sliceSummand c X i).left) :=
    Cofan.mk X.left (fun i ↦ (sliceSummandι c X i).left)
  let e : Cofan (fun i ↦ (sliceSummand c X i).left.obj) :=
    Cofan.mk X.left.obj (fun i ↦ (sliceSummandι c X i).left.hom)
  have sq (i : I) : IsPullback (e.inj i) (sliceSummand c X i).hom.hom X.hom.hom (c.inj i) :=
    (IsPullback.of_hasPullback X.hom (sharp.map (c.inj i))).map MarkedSSet.forget
  have hEval (k : SimplexCategoryᵒᵖ) :
      IsColimit (Cofan.mk (e.pt.obj k) (fun i ↦ (e.inj i).app k)) := by
    let ev := (CategoryTheory.evaluation _ (Type u)).obj k
    let C : Cofan (fun i ↦ (U i).obj k) := Cofan.mk (c.pt.obj k) (fun i ↦ (c.inj i).app k)
    have hC : IsColimit C := isColimitCofanMkObjOfIsColimit ev _ _ hc
    apply Nonempty.some
    apply (Cofan.nonempty_isColimit_iff_bijective_fromSigma _).2
    have pb (i : I) := (Types.isPullback_iff _ _ _ _).1 ((sq i).map ev)
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      change (e.inj i).app k x = (e.inj j).app k y at h
      have hi : i = j := CofanTypes.eq_of_inj_apply_eq_of_isColimit
        ((Cofan.isColimit_cofanTypes_iff C).2 ⟨hC⟩)
        ((sliceSummand c X i).hom.hom.app k x)
        ((sliceSummand c X j).hom.hom.app k y)
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (sq i).w k) x).symm.trans
          ((congrArg (X.hom.hom.app k ·) h).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (sq j).w k) y)))
      subst j
      have h₂ := Cofan.inj_injective_of_isColimit hC i
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (sq i).w k) x).symm.trans
          ((congrArg (X.hom.hom.app k ·) h).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (sq i).w k) y)))
      exact congrArg (Sigma.mk i) ((pb i).2.1 x y ⟨h, h₂⟩)
    · intro x
      obtain ⟨i, y, hy⟩ := Cofan.inj_jointly_surjective_of_isColimit hC (X.hom.hom.app k x)
      obtain ⟨z, hz, _⟩ := (pb i).2.2 x y hy.symm
      exact ⟨⟨i, z⟩, hz⟩
  have he : IsColimit e := evaluationJointlyReflectsColimits _ (fun k ↦
    (isColimitMapCoconeCofanMkEquiv ((CategoryTheory.evaluation _ _).obj k) _ _).symm (hEval k))
  suffices hd : IsColimit d by
    exact (isColimitMapCoconeCofanMkEquiv (Over.forget (sharp.obj c.pt)) _ _).symm hd
  refine Cofan.IsColimit.mk d ?_ ?_ ?_
  · intro s
    let s' := Cofan.mk s.pt.obj fun i ↦ (s.inj i).hom
    refine ⟨Cofan.IsColimit.desc he (fun i ↦ s'.inj i), ?_⟩
    intro g hg
    obtain ⟨i, z, hz⟩ := Cofan.inj_jointly_surjective_of_isColimit (hEval (op ⦋1⦌)) (SSet.yonedaEquiv g)
    let a := SSet.yonedaEquiv.symm z
    have ha : a ≫ (e.inj i) = g := by
      apply SSet.yonedaEquiv.injective
      dsimp only [a]
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hz
    have hMark : a ∈ (sliceSummand c X i).left.marked :=
      (mem_marked_iff_of_isPullback (IsPullback.of_hasPullback X.hom (sharp.map (c.inj i))) a).2
        ⟨ha ▸ hg, Set.mem_univ _⟩
    have hh : g ≫ Cofan.IsColimit.desc he (fun i ↦ s'.inj i) = a ≫ (s.inj i).hom := by
      rw [← ha, Category.assoc, Cofan.IsColimit.fac]
      rfl
    exact hh ▸ (s.inj i).map_mem hMark
  · intro s i
    exact MarkedSSet.hom_ext (Cofan.IsColimit.fac he _ i)
  · intro s m hm
    exact MarkedSSet.hom_ext (Cofan.IsColimit.hom_ext he _ _ (fun i ↦
      (congrArg MarkedSSet.Hom.hom (hm i)).trans
        (Cofan.IsColimit.fac he (fun j ↦ (s.inj j).hom) i).symm))

private abbrev realizedSummand (i : I) : coherentRealization.obj (U i) ⟶
    coherentRealization.obj c.pt := coherentRealization.map (c.inj i)

include hc

private def realizedSummandsIso :
    SimplicialCategoryCoproduct.obj (fun i ↦ coherentRealization.obj (U i)) ≅
      coherentRealization.obj c.pt :=
  (SimplicialCategoryCoproduct.isColimit _).coconePointUniqueUpToIso
    (isColimitCofanMkObjOfIsColimit coherentRealization U c.inj
      (IsColimit.ofIsoColimit hc (Cofan.ext (Iso.refl _) (by simp))))

private theorem realizedSummandsIso_hom (i : I) :
    SimplicialCategoryCoproduct.ι (fun j ↦ coherentRealization.obj (U j)) i ≫
      (realizedSummandsIso c hc).hom = realizedSummand c i :=
  (SimplicialCategoryCoproduct.isColimit (fun j ↦ coherentRealization.obj (U j))).fac
    (Cofan.mk (coherentRealization.obj c.pt) (realizedSummand c)) ⟨i⟩

private theorem realizedSummand_hom_isIso (i : I) (x y : coherentRealization.obj (U i)) :
    IsIso ((realizedSummand c i).map x y) := by
  rw [← realizedSummandsIso_hom c hc i]
  change IsIso ((SimplicialCategoryCoproduct.homIso _ i x y).hom ≫
    (realizedSummandsIso c hc).hom.map _ _)
  have := EndpointChain.homMap_isIso (realizedSummandsIso c hc) ⟨i, x⟩ ⟨i, y⟩
  infer_instance

private theorem realizedSummand_objects_cover (x : coherentRealization.obj c.pt) :
    ∃ (i : I) (y : coherentRealization.obj (U i)), (realizedSummand c i).obj y = x := by
  let e := realizedSummandsIso c hc
  cases hinv : e.inv.obj x with
  | mk i y =>
    refine ⟨i, y, ?_⟩
    rw [← realizedSummandsIso_hom c hc i]
    change e.hom.obj ⟨i, y⟩ = x
    rw [← hinv]
    exact congrArg (fun f : coherentRealization.obj c.pt ⟶ _ ↦ f.obj x) e.inv_hom_id

open CategoryTheory.EnrichedCategory in
private theorem no_realizedCrossVertex {i j : I} (h : i ≠ j)
    (x : coherentRealization.obj (U i)) (y : coherentRealization.obj (U j)) :
    IsEmpty (((realizedSummand c i).obj x ⟶[SSet.{u}] (realizedSummand c j).obj y).obj (op ⦋0⦌)) := by
  rw [← realizedSummandsIso_hom c hc i, ← realizedSummandsIso_hom c hc j]
  let e := realizedSummandsIso c hc
  refine ⟨fun z ↦ ?_⟩
  have := EndpointChain.homMap_isIso e ⟨i, x⟩ ⟨j, y⟩
  let w := (inv (e.hom.map ⟨i, x⟩ ⟨j, y⟩)).app (op ⦋0⦌) z
  cases w
  exact h rfl

open CategoryTheory.EnrichedCategory in
private def isInitial_extend_at_otherSummand {i j : I} (h : i ≠ j)
    (F : OriginalDiagram (U j)) (x : coherentRealization.obj (U i)) :
    IsInitial (((extend (realizedSummand c j)).obj F).value ((realizedSummand c i).obj x)) := by
  apply isInitialMarkedOfNoVertices
  change IsEmpty (Quot (SimplicialPresheafDiagram.Balance (realizedSummand c j)
    F.diagram.presheaf ((realizedSummand c i).obj x) (op ⦋0⦌)))
  constructor
  exact Quot.ind (fun z ↦ (no_realizedCrossVertex c hc h x z.1).false z.2.1)

private theorem isIso_straighteningSliceSummandι (X : MarkedSSetOver c.pt)
    (i : I) (x : coherentRealization.obj (U i)) :
    IsIso ((evaluate ((realizedSummand c i).obj x)).map
      ((stId c.pt).map (sliceSummandι c X i))) := by
  let E := evaluate ((realizedSummand c i).obj x)
  let S₀ := stId c.pt
  let : PreservesColimits E := (cofreeMarkedEvaluationAdjunction _).leftAdjoint_preservesColimits
  let : PreservesColimits S₀ := (markedAdj (S := c.pt)).leftAdjoint_preservesColimits
  let d := Cofan.mk ((S₀ ⋙ E).obj X) (fun j ↦ (S₀ ⋙ E).map (sliceSummandι c X j))
  have hd : IsColimit d := isColimitCofanMkObjOfIsColimit (S₀ ⋙ E) _ _ (sliceSummands_isColimit c hc X)
  have hOther (j : I) (h : i ≠ j) :
      IsInitial ((S₀ ⋙ E).obj ((Over.map (sharp.map (c.inj j))).obj (sliceSummand c X j))) := by
    let e := (coherentMarkedStraighteningRestriction (c.inj j) (𝟙 _)).app (sliceSummand c X j)
    have hLabel : coherentRealization.map (c.inj j) ≫ 𝟙 _ = realizedSummand c j := Category.comp_id _
    let e' := E.mapIso (e ≪≫ eqToIso (congrArg (fun a ↦ (extend a).obj
      ((stId (U j)).obj (sliceSummand c X j))) hLabel))
    exact (isInitial_extend_at_otherSummand c hc h _ x).ofIso e'.symm
  classical
  let leg (j : I) : (S₀ ⋙ E).obj ((Over.map (sharp.map (c.inj j))).obj (sliceSummand c X j)) ⟶
      (S₀ ⋙ E).obj ((Over.map (sharp.map (c.inj i))).obj (sliceSummand c X i)) :=
    if h : j = i then eqToHom (by subst j; rfl) else (hOther j (Ne.symm h)).to _
  refine ⟨⟨Cofan.IsColimit.desc hd leg, ?_, ?_⟩⟩
  · change d.inj i ≫ Cofan.IsColimit.desc hd leg = 𝟙 _
    rw [Cofan.IsColimit.fac]
    simp [leg]
  · apply Cofan.IsColimit.hom_ext hd
    intro j
    change (d.inj j ≫ Cofan.IsColimit.desc hd leg) ≫ d.inj i = d.inj j ≫ 𝟙 _
    rw [Cofan.IsColimit.fac, Category.comp_id]
    by_cases h : j = i
    · subst j
      simp [leg]
    · exact (hOther j (Ne.symm h)).hom_ext _ _

private theorem isIso_straighteningCoproductPullbackComparison (X : MarkedSSetOver c.pt)
    (i : I) (x : coherentRealization.obj (U i)) :
    IsIso ((evaluate x).map (coherentMarkedStraighteningPullbackComparison (c.inj i) (𝟙 _) X)) := by
  let a := coherentRealization.map (c.inj i) ≫ 𝟙 _
  have ha : a = realizedSummand c i := Category.comp_id _
  have (y z : coherentRealization.obj (U i)) : IsIso (a.map y z) := by
    rw [ha]
    exact realizedSummand_hom_isIso c hc i y z
  let e := coherentMarkedStraighteningRestriction (c.inj i) (𝟙 _)
  let t := e.inv.app (sliceSummand c X i) ≫ (stId c.pt).map (sliceSummandι c X i)
  let b := (extendAdjunction a).homEquiv _ _ t
  let u := (restrictionValueNatIso a x).hom.app ((stId c.pt).obj X)
  have h := extendAdjunction_homEquiv_evaluate a _ _ t x
  have hs : IsIso ((evaluate (a.obj x)).map ((stId c.pt).map (sliceSummandι c X i))) := by
    rw [ha]
    exact isIso_straighteningSliceSummandι c hc X i x
  have ht : IsIso ((evaluate (a.obj x)).map t) := by
    dsimp only [t]
    rw [CategoryTheory.Functor.map_comp]
    infer_instance
  change IsIso ((evaluate x).map b)
  apply (isIso_comp_right_iff _ u).1
  change IsIso ((evaluate x).map b ≫ u)
  rw [h]
  infer_instance

omit hc in
private theorem weakEquivalence_sigmaMap {C : Type*} [Category C] [ModelCategory C]
    [HasCoproductsOfShape I C] {X Y : I → C} (f : ∀ i, X i ⟶ Y i)
    (hX : ∀ i, IsCofibrant (X i)) (hY : ∀ i, IsCofibrant (Y i))
    (hf : ∀ i, WeakEquivalence (f i)) :
    WeakEquivalence (Limits.Sigma.map f) := by
  let d (i : I) : CofibrantBrownFactorization (f i) :=
    letI := hX i
    letI := hY i
    Classical.choice inferInstance
  have ht {A B : I → C} (g : ∀ i, A i ⟶ B i) (hg : ∀ i, trivialCofibrations C (g i)) :
      WeakEquivalence (Limits.Sigma.map g) := by
    let : (trivialCofibrations C).IsStableUnderCoproductsOfShape I := by
      rw [← fibrations_llp]
      infer_instance
    have hd : trivialCofibrations C (Limits.Sigma.map g) :=
      IsStableUnderColimitsOfShape.condition _ _ _ _ (coproductIsCoproduct A)
        (coproductIsCoproduct B) (Discrete.natTrans (fun i ↦ g i.as))
        (fun i ↦ hg i.as) _ (fun i ↦ Sigma.ι_map g i.as)
    exact ((mem_trivialCofibrations_iff _).1 hd).2
  have hp : WeakEquivalence (Limits.Sigma.map (fun i ↦ (d i).p)) := by
    have := ht (fun i ↦ (d i).s) (fun i ↦ (mem_trivialCofibrations_iff _).2
      ⟨inferInstance, inferInstance⟩)
    apply weakEquivalence_of_precomp_of_fac (fg := 𝟙 _)
      (f := Limits.Sigma.map (fun i ↦ (d i).s))
    ext i
    simp
  have hi := ht (fun i ↦ (d i).i) (fun i ↦ by
    let := hf i
    exact (mem_trivialCofibrations_iff _).2 ⟨inferInstance, inferInstance⟩)
  have he : Limits.Sigma.map (fun i ↦ (d i).i) ≫ Limits.Sigma.map (fun i ↦ (d i).p) =
      Limits.Sigma.map f := by
    ext i
    simp
  rw [← he]
  infer_instance

private theorem weakEquivalence_of_sliceSummands
    (MS : MarkedOriginalSharpModels c.pt) (M : ∀ i, MarkedOriginalSharpModels (U i))
    {X Y : MarkedSSetOver c.pt} (f : X ⟶ Y)
    (h : ∀ i, letI := (M i).slice; WeakEquivalence ((Over.pullback (sharp.map (c.inj i))).map f)) :
    letI := MS.slice; WeakEquivalence f := by
  let := MS.slice
  let P (i : I) := Over.map (sharp.map (c.inj i))
  let g (i : I) := (P i).map ((Over.pullback (sharp.map (c.inj i))).map f)
  have hg (i : I) : WeakEquivalence (g i) := by
    let := (M i).slice
    have hf : cartesianEquivalences (U i) ((Over.pullback (sharp.map (c.inj i))).map f) :=
      (M i).slice_weak ▸ (weakEquivalence_iff _).1 (h i)
    have hp : cartesianEquivalences c.pt (g i) := MarkedSSet.cartesianEquivalence_postcompose hf
    exact (weakEquivalence_iff _).2 (MS.slice_weak.symm ▸ hp)
  have hw := weakEquivalence_sigmaMap g (fun _ ↦ MS.slice_allCofibrant _)
    (fun _ ↦ MS.slice_allCofibrant _) hg
  let eX := (coproductIsCoproduct _).coconePointUniqueUpToIso (sliceSummands_isColimit c hc X)
  let eY := (coproductIsCoproduct _).coconePointUniqueUpToIso (sliceSummands_isColimit c hc Y)
  have hn : eX.hom ≫ f = Limits.Sigma.map g ≫ eY.hom := by
    apply (coproductIsCoproduct _).hom_ext
    intro i
    change Sigma.ι _ i.as ≫ eX.hom ≫ f = Sigma.ι _ i.as ≫ Limits.Sigma.map g ≫ eY.hom
    have hX : Sigma.ι _ i.as ≫ eX.hom = sliceSummandι c X i.as :=
      (coproductIsCoproduct _).fac _ i
    have hY : Sigma.ι _ i.as ≫ eY.hom = sliceSummandι c Y i.as :=
      (coproductIsCoproduct _).fac _ i
    rw [← Category.assoc, hX, Sigma.ι_map_assoc, hY]
    exact ((Over.mapPullbackAdj (sharp.map (c.inj i.as))).counit.naturality f).symm
  exact weakEquivalence_of_precomp_of_fac hn

/-- The original marked criterion is closed under arbitrary small coproducts.
The local input is applied to the transpose of the actual restricted map. -/
private theorem markedOriginalCriterion_coproduct
    (MS : MarkedOriginalSharpModels c.pt) (M : ∀ i, MarkedOriginalSharpModels (U i))
    (hM : ∀ i, (M i).Criterion) : MS.Criterion := by
  obtain ⟨N, hC, hW, hFib, _⟩ := exists_originalAbsoluteModel.{u}
  let := N
  let := MS.slice
  let := MS.projective
  let : absoluteCartesianEquivalences.{u}.RespectsIso := by
    rw [← hW]
    infer_instance
  let : CategoryWithWeakEquivalences (MarkedSSetOver c.pt) := MS.slice.categoryWithWeakEquivalences
  let adj := markedAdj (S := c.pt)
  have forward (X : MarkedSSetOver c.pt) (F : OriginalDiagram c.pt) [IsFibrant F]
      (f : (stId c.pt).obj X ⟶ F) (hf : WeakEquivalence f) :
      WeakEquivalence (C := MarkedSSetOver c.pt) (adj.homEquiv X F f) := by
    apply weakEquivalence_of_sliceSummands c hc MS M
    intro i
    let := (M i).slice
    let := (M i).projective
    let : CategoryWithWeakEquivalences (MarkedSSetOver (U i)) := (M i).slice.categoryWithWeakEquivalences
    let : CategoryWithCofibrations (MarkedSSetOver (U i)) := (M i).slice.categoryWithCofibrations
    let a := coherentRealization.map (c.inj i) ≫ 𝟙 _
    let X' := sliceSummand c X i
    let F' := (restrict a).obj F
    let e := coherentMarkedUnstraighteningRestriction (c.inj i) (𝟙 _)
    let b := coherentMarkedStraighteningPullbackComparison (c.inj i) (𝟙 _) X
    let v := b ≫ (restrict a).map f
    let : IsCofibrant X' := (M i).slice_allCofibrant X'
    let : IsFibrant F' := isFibrant_restrict_of_originalClasses a hFib
      (M i).projective_fibrations MS.projective_fibrations F
    have hv : WeakEquivalence v := by
      rw [weakEquivalence_iff, (M i).projective_weak]
      intro x
      let E := evaluate x
      have he : IsIso (E.map b) := isIso_straighteningCoproductPullbackComparison c hc X i x
      have hf' : absoluteCartesianEquivalences ((evaluate (a.obj x)).map f) :=
        (MS.projective_weak ▸ (weakEquivalence_iff _).1 hf) _
      change absoluteCartesianEquivalences (E.map v)
      rw [CategoryTheory.Functor.map_comp]
      apply (absoluteCartesianEquivalences.cancel_left_of_respectsIso _ _).2
      have hem := (restrictionValueNatIso a x).hom.naturality f
      exact (absoluteCartesianEquivalences.cancel_right_of_respectsIso _ ((restrictionValueNatIso a x).hom.app F)).1
        (hem.symm ▸ (absoluteCartesianEquivalences.cancel_left_of_respectsIso _ _).2 hf')
    have hw := (hM i X' F' ((markedAdj (S := U i)).homEquiv X' F' v)).2
      (by rw [Equiv.symm_apply_apply]; exact hv)
    let W := cartesianEquivalences (U i)
    let : W.RespectsIso := by
      dsimp only [W]
      rw [← (M i).slice_weak]
      infer_instance
    have hw' : W ((markedAdj (S := U i)).homEquiv X' F' v) := by
      dsimp only [W]
      rw [← (M i).slice_weak]
      exact (weakEquivalence_iff _).1 hw
    have hEq := coherentMarkedStraighteningPullbackComparison_homEquiv (c.inj i) (𝟙 _) X F f
    have hCart : W ((Over.pullback (sharp.map (c.inj i))).map (adj.homEquiv X F f)) :=
      (W.cancel_right_of_respectsIso _ (e.hom.app F)).1 (hEq.symm ▸ hw')
    rw [weakEquivalence_iff, (M i).slice_weak]
    exact hCart
  intro X F _ _ g
  let f := (adj.homEquiv X F).symm g
  have hTranspose := (adj.homEquiv X F).apply_symm_apply g
  refine ⟨fun hg ↦ ?_, fun hf ↦ hTranspose ▸ forward X F f hf⟩
  let V := FibrantObject.HoCat.resolutionObj ((stId c.pt).obj X)
  let j := FibrantObject.HoCat.iResolutionObj ((stId c.pt).obj X)
  have sq : CommSq f j (terminal.from F) (terminal.from V) := ⟨Subsingleton.elim _ _⟩
  let k := sq.lift
  have hk : j ≫ k = f := sq.fac_left
  have hh : adj.homEquiv X V j ≫ (markedUn (S := c.pt)).map k = g := by
    rw [← adj.homEquiv_naturality_right, hk, hTranspose]
  have := forward X V j inferInstance
  have hu : WeakEquivalence (C := MarkedSSetOver c.pt) ((markedUn (S := c.pt)).map k) :=
    weakEquivalence_of_precomp_of_fac hh
  have hClass {A B : OriginalDiagram c.pt} (v : A ⟶ B) :
      WeakEquivalence v ↔ ∀ b, absoluteCartesianEquivalences (component v b) := by
    rw [weakEquivalence_iff, MS.projective_weak]
    rfl
  have hu' : cartesianEquivalences c.pt ((markedUn (S := c.pt)).map k) :=
    MS.slice_weak ▸ (weakEquivalence_iff _).1 hu
  have := (unstraightening_reflects_fibrant_equivalence hC hW MS.projective_fibrations
    hClass k).1 hu'
  change WeakEquivalence f
  rw [← hk]
  infer_instance

end Coproduct

/-- Transport the criterion along a simplicial isomorphism by viewing it
as a coproduct with one summand. -/
private theorem markedOriginalCriterion_of_iso {S T : SSet.{u}} (e : S ≅ T)
    (MS : MarkedOriginalSharpModels S) (MT : MarkedOriginalSharpModels T)
    (hS : MS.Criterion) : MT.Criterion := by
  let c : Cofan (fun _ : PUnit.{u + 1} ↦ S) := Cofan.mk T (fun _ ↦ e.hom)
  have hc : IsColimit c :=
    Cofan.IsColimit.mk c (fun d ↦ e.inv ≫ d.inj PUnit.unit)
      (fun d ⟨⟩ ↦ by simp [c])
      (fun d m hm ↦ by
        exact e.eq_inv_comp.2 (hm PUnit.unit))
  exact markedOriginalCriterion_coproduct c hc MT (fun _ ↦ MS) (fun _ ↦ hS)

private abbrev MarkedOriginalSharpModels.RightEssentiallySurjective {S : SSet.{u}}
    (M : MarkedOriginalSharpModels S) : Prop :=
  let := M.slice
  let := M.projective
  M.adjunction.rightDerived.EssSurj

private theorem originalUnstraightening_markedAnodyne_rlp {S : SSet.{u}}
    (M : MarkedOriginalSharpModels S) (G : OriginalDiagram S)
    (hG : letI := M.projective; IsFibrant G) :
    markedAnodyne.rlp ((coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj S))).obj G).hom := by
  let := M.projective
  let : IsFibrant G := hG
  have hp : projectiveFibrations (coherentRealization.obj S) (terminal.from G) :=
    M.projective_fibrations ▸ mem_fibrations _
  exact (coherentMarkedUnstraightening_isCartesianFibrant (𝟙 _) terminalIsTerminal hp).rlp_markedAnodyne

/-- The sharp counit test on bifibrant diagrams makes the counit of the original
derived adjunction invertible on the whole projective localization. -/
private theorem markedOriginalDerivedCounit_isIso_of_sharpEnd {S : SSet.{u}}
    (M : MarkedOriginalSharpModels S)
    (hSharp : letI := M.projective
      ∀ (F G : OriginalDiagram S) [IsCofibrant F] [IsFibrant F] [IsCofibrant G] [IsFibrant G],
        simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd F G)) :
    letI := M.slice; letI := M.projective; IsIso M.adjunction.derivedAdjunction.counit := by
  let := M.slice
  let := M.projective
  let q := M.adjunction
  let E := markedAdj (S := S)
  let Q := (weakEquivalences (OriginalDiagram S)).Q
  have hIso (F : OriginalDiagram S) [IsCofibrant F] [IsFibrant F] :
      IsIso (q.derivedAdjunction.counit.app (Q.obj F)) := by
    let X := (markedUn (S := S)).obj F
    let := M.slice_allCofibrant X
    have : WeakEquivalence (E.counit.app F) :=
      (originalSharpEnd_equivalences_iff_counit q M.slice_cofibrations M.slice_weak
        M.projective_cofibrations M.projective_weak M.projective_fibrations M.slice_allCofibrant F).1
        (fun G _ _ ↦ hSharp F G)
    have hc : E.homEquiv X F (E.counit.app F) = 𝟙 X := by
      rw [Adjunction.homEquiv_unit, E.right_triangle_components]
    have h := q.derived_homEquiv (E.counit.app F)
    change (q.derivedAdjunction.homEquiv _ _)
        (q.leftComparison.app X ≫ Q.map (E.counit.app F)) =
      (weakEquivalences (MarkedSSetOver S)).Q.map (E.homEquiv X F (E.counit.app F)) ≫
        q.rightComparison.app F at h
    rw [hc, CategoryTheory.Functor.map_id, Category.id_comp] at h
    have he := congrArg (q.derivedAdjunction.homEquiv _ _).symm h
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit] at he
    change _ = q.leftDerived.map (q.rightComparison.app F) ≫
      q.derivedAdjunction.counit.app (Q.obj F) at he
    have : IsIso (Q.map (E.counit.app F)) :=
      Localization.inverts Q _ _ (mem_weakEquivalences _)
    exact (isIso_comp_left_iff (q.leftDerived.map (q.rightComparison.app F)) _).1
      (by rw [← he]; infer_instance)
  have (Y : (weakEquivalences (OriginalDiagram S)).Localization) :
      IsIso (q.derivedAdjunction.counit.app Y) := by
    let F := Q.objPreimage Y
    let G := FibrantObject.HoCat.resolutionObj F
    let H := CofibrantObject.HoCat.resolutionObj G
    let p := CofibrantObject.HoCat.pResolutionObj G
    let : IsFibrant H := isFibrant_of_fibration p
    have : IsIso (Q.map p) := Localization.inverts Q _ p (mem_weakEquivalences p)
    have : IsIso (Q.map (FibrantObject.HoCat.iResolutionObj F)) :=
      Localization.inverts Q _ _ (mem_weakEquivalences _)
    let e := asIso (Q.map p) ≪≫
      (asIso (Q.map (FibrantObject.HoCat.iResolutionObj F))).symm ≪≫ Q.objObjPreimageIso Y
    exact (NatTrans.isIso_app_iff_of_iso _ e).1 (hIso H)
  exact NatIso.isIso_of_isIso_app _

/-- Detection on the original sharp map gives the ordinary counit test on
fibrant and cofibrant diagrams, and hence on all fibrant diagrams. -/
private theorem markedOriginalCriterion_of_sharpEnd {S : SSet.{u}}
    (M : MarkedOriginalSharpModels S) (hEss : M.RightEssentiallySurjective)
    (hSharp : letI := M.projective
      ∀ (F G : OriginalDiagram S) [IsCofibrant F] [IsFibrant F] [IsCofibrant G] [IsFibrant G],
        simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd F G)) :
    M.Criterion := by
  let := M.slice
  let := M.projective
  let : M.adjunction.rightDerived.EssSurj := hEss
  let q := M.adjunction
  have : IsIso q.derivedAdjunction.counit :=
    markedOriginalDerivedCounit_isIso_of_sharpEnd M hSharp
  let ff := q.derivedAdjunction.fullyFaithfulROfIsIsoCounit
  let := ff.full
  let := ff.faithful
  exact q.right_isEquivalence_iff_criterion.1 ⟨ff.faithful, ff.full, hEss⟩

/-- Closure under the original monomorphic pushout of bases. The other input
for the criterion is essential surjectivity of the original right derived functor. -/
private theorem markedOriginalCriterion_of_attachment
    {A T B S : SSet.{u}} {i : A ⟶ T} {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S}
    (s : IsPushout i j l r) [Mono i]
    [ModelCategory SmallSimplicialCategory.{u}]
    (hBC : cofibrations SmallSimplicialCategory.{u} =
      weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (MA : MarkedOriginalSharpModels A) (MT : MarkedOriginalSharpModels T)
    (MB : MarkedOriginalSharpModels B) (MS : MarkedOriginalSharpModels S)
    (hA : MA.Criterion) (hT : MT.Criterion) (hB : MB.Criterion)
    (hEss : MS.RightEssentiallySurjective) : MS.Criterion := by
  obtain ⟨N, hC, hW, hF, _⟩ := exists_originalAbsoluteModel.{u}
  let := N
  let := MS.projective
  apply markedOriginalCriterion_of_sharpEnd MS hEss
  intro F G _ _ _ _
  exact geometricWeakEquivalence_originalSharpEnd_of_attachment s hBC hC hW hF
    MS.projective_cofibrations MS.projective_weak MS.projective_fibrations MA MT MB hA hT hB
    F G (originalUnstraightening_markedAnodyne_rlp MS G inferInstance)

open SSet.relativeCellComplexOfMono in
/-- The actual skeletal successor uses the coproduct of boundary inclusions
and the original attaching map on the previous skeleton. -/
private theorem markedOriginalCriterion_skeletalSuccessor (S : SSet.{u}) (n : ℕ)
    [ModelCategory SmallSimplicialCategory.{u}]
    (hBC : cofibrations SmallSimplicialCategory.{u} =
      weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (M : ∀ T : SSet.{u}, MarkedOriginalSharpModels T)
    (hBoundary : (M (sigmaBoundary (Subcomplex.ι (⊥ : S.Subcomplex)) n)).Criterion)
    (hSimplex : (M (sigmaStdSimplex (Subcomplex.ι (⊥ : S.Subcomplex)) n)).Criterion)
    (hPrev : (M ((markedStraighteningSkeletalBases S).obj n).left).Criterion)
    (hEss : (M ((markedStraighteningSkeletalBases S).obj (n + 1)).left).RightEssentiallySurjective) :
    (M ((markedStraighteningSkeletalBases S).obj (n + 1)).left).Criterion := by
  let i := Subcomplex.ι (⊥ : S.Subcomplex)
  exact markedOriginalCriterion_of_attachment (isPushout_markedStraighteningSkeletalSuccessor S n) hBC
    (M (sigmaBoundary i n)) (M (sigmaStdSimplex i n))
    (M ((markedStraighteningSkeletalBases S).obj n).left)
    (M ((markedStraighteningSkeletalBases S).obj (n + 1)).left) hBoundary hSimplex hPrev hEss

private def markedStraighteningSkeletalStageIso (S : SSet.{u}) (n : ℕ)
    [S.HasDimensionLT n] : ((markedStraighteningSkeletalBases S).obj n).left ≅ S := by
  have hs : S.skeleton n = ⊤ := by
    rw [Subcomplex.eq_top_iff_of_hasDimensionLT _ n]
    intro d hd
    exact fun x _ ↦ S.mem_skeleton x hd
  let i := Subcomplex.ι (⊥ : S.Subcomplex)
  have hi : skeletonOfMono i n = ⊤ := by
    simp only [skeletonOfMono, OrderHom.coe_mk, hs, sup_top_eq]
  exact Subcomplex.eqToIso hi ≪≫ Subcomplex.topIso S

open SSet.relativeCellComplexOfMono in
/-- The vertex skeleton is the coproduct of the actual zero-dimensional cells. -/
private theorem markedOriginalCriterion_skeletalStageOne (S : SSet.{u})
    (M : ∀ T : SSet.{u}, MarkedOriginalSharpModels T) :
    (M ((markedStraighteningSkeletalBases S).obj 1).left).Criterion := by
  let i := Subcomplex.ι (⊥ : S.Subcomplex)
  have hEmpty : IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  have hA : IsInitial (sigmaBoundary i 0) := by
    refine IsInitial.ofUniqueHom (fun T ↦ Limits.Sigma.desc (fun _ ↦ hEmpty.to T)) ?_
    intro T f
    apply Limits.Sigma.hom_ext
    intro j
    exact hEmpty.hom_ext _ _
  have hT : IsInitial ((markedStraighteningSkeletalBases S).obj 0).left :=
    (Subcomplex.isInitialBot (X := S)).ofIso (SSet.relativeCellComplex S).isoBot.symm
  have : IsIso (t i 0) := isIso_of_isInitial hA hT _
  have : IsIso (b i 0) := (isPushout_markedStraighteningSkeletalSuccessor S 0).isIso_inl_of_isIso
  apply markedOriginalCriterion_of_iso (asIso (b i 0)) (M (sigmaStdSimplex i 0)) _
  exact markedOriginalCriterion_coproduct _ (coproductIsCoproduct
    (fun _ : Cell i 0 ↦ (Δ[0] : SSet.{u}))) _
    (fun _ ↦ M (Δ[0] : SSet.{u})) (fun _ ↦ markedOriginalCriterion_simplex 0 _)

open SSet.relativeCellComplexOfMono in
/-- Every actual stage satisfies the criterion once the original right derived
functors at successor stages are essentially surjective. In dimension `n`,
each boundary is already its own `n`-th skeletal stage. -/
private theorem markedOriginalCriterion_skeletalStages
    [ModelCategory SmallSimplicialCategory.{u}]
    (hBC : cofibrations SmallSimplicialCategory.{u} =
      weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (M : ∀ T : SSet.{u}, MarkedOriginalSharpModels T)
    (hEss : ∀ (S : SSet.{u}) (n : ℕ),
      let i := Subcomplex.ι (⊥ : S.Subcomplex)
      (M (sigmaBoundary i n)).Criterion →
      (M (sigmaStdSimplex i n)).Criterion →
      (M ((markedStraighteningSkeletalBases S).obj n).left).Criterion →
      (M ((markedStraighteningSkeletalBases S).obj (n + 1)).left).RightEssentiallySurjective) :
    ∀ (n : ℕ) (S : SSet.{u}), (M ((markedStraighteningSkeletalBases S).obj n).left).Criterion := by
  intro n
  induction n with
  | zero =>
    intro S
    exact markedOriginalCriterion_initial
      ((Subcomplex.isInitialBot (X := S)).ofIso (SSet.relativeCellComplex S).isoBot.symm) _
  | succ n ih =>
    intro S
    let i := Subcomplex.ι (⊥ : S.Subcomplex)
    let A := (∂Δ[n] : SSet.{u})
    let B := (Δ[n] : SSet.{u})
    have hA : (M A).Criterion :=
      markedOriginalCriterion_of_iso (markedStraighteningSkeletalStageIso A n) _ _ (ih A)
    have hBoundary : (M (sigmaBoundary i n)).Criterion :=
      markedOriginalCriterion_coproduct _ (coproductIsCoproduct (fun _ : Cell i n ↦ A))
        _ (fun _ ↦ M A) (fun _ ↦ hA)
    have hSimplex : (M (sigmaStdSimplex i n)).Criterion :=
      markedOriginalCriterion_coproduct _ (coproductIsCoproduct (fun _ : Cell i n ↦ B))
        _ (fun _ ↦ M B) (fun _ ↦ markedOriginalCriterion_simplex n (M B))
    exact markedOriginalCriterion_skeletalSuccessor S n hBC M hBoundary hSimplex (ih S)
      (hEss S n hBoundary hSimplex (ih S))

open MarkedSimplicialPresheafDiagram.MarkedBarFamily in
/-- The original global comparison uses the actual colimit of the skeletal
diagram and its monomorphic transitions. -/
private theorem geometricWeakEquivalence_originalSharpEnd_of_skeletalStages
    {S : SSet.{u}} (M : ∀ T : SSet.{u}, MarkedOriginalSharpModels T)
    (hStages : ∀ n, (M ((markedStraighteningSkeletalBases S).obj n).left).Criterion)
    (F G : OriginalDiagram S)
    (hF : letI := (M S).projective; IsCofibrant F ∧ IsFibrant F)
    (hG : letI := (M S).projective; IsFibrant G) :
    simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd F G) := by
  obtain ⟨N, _, hW, hFib, _⟩ := exists_originalAbsoluteModel.{u}
  let := N
  let := (M S).projective
  let : IsCofibrant F := hF.1
  let : IsFibrant F := hF.2
  let : IsFibrant G := hG
  exact geometricWeakEquivalence_originalSharpEnd_of_sequentialAttachment
    (markedStraighteningSkeletalBases S) (markedStraighteningSkeletalLegs S) F G
    (isColimit_markedStraighteningSkeletalBases S) (mono_markedStraighteningSkeletalSuccessor S)
    hW hFib (M S).projective_cofibrations (M S).projective_weak (M S).projective_fibrations
    (originalUnstraightening_markedAnodyne_rlp (M S) G hG)
    (fun n ↦ M ((markedStraighteningSkeletalBases S).obj n).left) hStages

end
end HigherToposTheory
