module

import all Examples.FullKappaSmallColimits
import HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter5.KappaContinuity
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.InitialObjects
import LeanFormalizations.Quasicategories.RightExactColimits
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms

/-!
The nerve of the natural numbers is countable and has a nondegenerate simplex in every
dimension. Its alternating diagram in the codiscrete nerve on two objects has an actual
colimit cone with apex `false`. The functor interchanging the objects sends it to the cone
with apex `true`. We check the stage maps and the prefix, nerve and spine restrictions of
the same decomposition cone before and after applying the functor.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open HigherToposTheory.DiagramDecomposition
open LeanFormalizations.Quasicategories
  (isInitial_iff_boundary mono_rightConeInclusion PreservesKappaSmallColimits)
open scoped Cardinal CategoryTheory.Prod Simplicial

namespace FullKappaSmallColimitPreservationExamples

private abbrev K := nerve (ULift.{0} ℕ)
private abbrev B := nerve (Codiscrete Bool)
private noncomputable abbrev κ := Cardinal.aleph.{1} 1

private def alternating : ULift.{0} ℕ ⥤ Codiscrete Bool where
  obj n := Codiscrete.mk (decide (n.down % 2 = 1))
  map _ := PUnit.unit

private def swapFunctor : Codiscrete Bool ⥤ Codiscrete Bool := Codiscrete.functorOfFun Bool.not

private abbrev swap : B ⟶ B := CategoryTheory.nerveMap swapFunctor

private def cocone : Cocone alternating where
  pt := Codiscrete.mk false
  ι.app _ := PUnit.unit
  ι.naturality _ _ _ := Subsingleton.elim _ _

private noncomputable def original : simplicialRightCone K ⟶ B := nerveCoconeDiagram cocone

private theorem isColimitDiagram_codiscrete {L : SSet.{0}}
    (c : simplicialRightCone L ⟶ B) : IsColimitDiagram c := by
  let p := simplicialJoinInl L Δ[0] ≫ c
  change LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory p) _
  refine isInitial_iff_boundary.2 fun n a _ ↦ ?_
  let e := simplicialUndercategoryHomEquiv p (∂Δ[n + 1] : SSet.{0})
  let aBar := e a
  let j := simplicialJoinBifunctor.map (𝟙 L ×ₘ (boundary (n + 1)).ι)
  let : Mono j := simplicialJoin_map_mono _ _
  have hj := SSet.rlp_terminal_from_nerveCodiscrete Bool j (show Mono j by infer_instance)
  let sq : CommSq aBar.val j (terminal.from B) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have : sq.HasLift := hj.sq_hasLift sq
  have hw : simplicialJoinInl L Δ[n + 1] ≫ sq.lift = p := by
    have hin : simplicialJoinInl L (∂Δ[n + 1] : SSet.{0}) ≫ j =
        simplicialJoinInl L Δ[n + 1] :=
      (simplicialJoinInl_naturality (𝟙 L) (boundary (n + 1)).ι).trans (Category.id_comp _)
    rw [← hin, Category.assoc, sq.fac_left]
    exact aBar.property
  refine ⟨(simplicialUndercategoryHomEquiv p _).symm ⟨sq.lift, hw⟩, ?_⟩
  apply e.injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
  exact sq.fac_left

private theorem closed_codiscrete : IsKappaClosed B κ where
  quasicategory := inferInstance
  isRegular := Cardinal.isRegular_aleph_one
  exists_colimit {L} _ p := by
    have hi := SSet.rlp_terminal_from_nerveCodiscrete Bool (simplicialJoinInl L Δ[0])
      (mono_rightConeInclusion L)
    let sq : CommSq p (simplicialJoinInl L Δ[0]) (terminal.from B) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    have : sq.HasLift := hi.sq_hasLift sq
    let x := (simplicialUndercategoryVertexEquiv p).symm ⟨sq.lift, sq.fac_left⟩
    refine ⟨x, (isInfinityColimit_iff_isColimitDiagram p x).2 ?_⟩
    simpa only [x, Equiv.apply_symm_apply] using isColimitDiagram_codiscrete sq.lift

private theorem swap_tests : PreservesPushouts swap ∧ PreservesKappaSmallCoproducts swap κ :=
  ⟨fun c _ ↦ isColimitDiagram_codiscrete (c ≫ swap),
    fun _ _ c _ ↦ isColimitDiagram_codiscrete (c ≫ swap)⟩

example : PreservesKappaSmallColimits swap κ :=
  (preservesKappaSmallColimits_iff_preservesPushouts_and_preservesKappaSmallCoproducts
    closed_codiscrete swap).2 swap_tests

theorem alternating_is_nonconstant :
    (CategoryTheory.nerveMap alternating).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up 0)) ≠
      (CategoryTheory.nerveMap alternating).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up 1)) := by
  simp only [nerveMap_app_mk₀]
  intro h
  have he := congrArg (fun x : B _⦋0⦌ ↦ (x.obj 0).as) h
  change false = true at he
  exact Bool.noConfusion he

theorem original_postcomp_is_colimit : IsColimitDiagram (original ≫ swap) :=
  isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts closed_codiscrete
    swap_tests.1 swap_tests.2
    (FullKappaSmallColimitsExamples.ordinalNerve_hasCardinalLT Cardinal.aleph0_lt_aleph_one)
    original (isColimitDiagram_codiscrete original)

theorem original_apex : simplicialRightConePoint.app K ≫ original =
    SSet.yonedaEquiv.symm (nerveEquiv.symm (Codiscrete.mk false)) :=
  nerveCoconeDiagram_inr cocone

theorem original_postcomp_apex :
    simplicialRightConePoint.app K ≫ (original ≫ swap) =
      SSet.yonedaEquiv.symm (nerveEquiv.symm (Codiscrete.mk true)) := by
  change simplicialJoinInr K Δ[0] ≫ nerveCoconeDiagram cocone ≫ swap = _
  rw [nerveCoconeDiagram_inr_assoc]
  apply (SSet.yonedaEquiv (X := B) (n := ⦋0⦌)).injective
  simp only [SSet.yonedaEquiv_comp]
  exact nerveMap_app_mk₀ _ _

/-- The supplied stage cones and the original colimit cone recur by equality in both
decompositions. The same postcomposition also carries the full sequential restriction
and its spine to colimit cones. -/
theorem original_maps :
    let F := natSkeletalDiagram K
    let stage := fun i ↦ simplicialRightConeFunctor.map (F.obj i).hom ≫ original
    ∃ (q : decompositionSSet F ⟶ B) (b : simplicialRightCone (decompositionSSet F) ⟶ B),
      let e := simplicialRightConeFunctor.map (nerveInclusion F) ≫ b
      (∀ d, ¬ K.HasDimensionLT d) ∧
      (∀ i, coneMap F i ≫ q = stage i ∧ IsColimitDiagram (stage i) ∧
        coneMap F i ≫ (q ≫ swap) = stage i ≫ swap ∧ IsColimitDiagram (stage i ≫ swap)) ∧
      prefixInclusion F ≫ q = CategoryTheory.nerveMap alternating ∧
      prefixInclusion F ≫ (q ≫ swap) = CategoryTheory.nerveMap alternating ≫ swap ∧
      simplicialRightConeDiagram.app (decompositionSSet F) ≫ b = q ∧
      simplicialRightConeDiagram.app (decompositionSSet F) ≫ (b ≫ swap) = q ≫ swap ∧
      simplicialRightConeFunctor.map (prefixInclusion F) ≫ b = original ∧
      simplicialRightConeFunctor.map (prefixInclusion F) ≫ (b ≫ swap) = original ≫ swap ∧
      simplicialRightConeFunctor.map (nerveInclusion F) ≫ (b ≫ swap) = e ≫ swap ∧
      simplicialRightConeFunctor.map natSpine.ι ≫ (e ≫ swap) =
        (simplicialRightConeFunctor.map natSpine.ι ≫ e) ≫ swap ∧
      IsColimitDiagram e ∧ IsColimitDiagram (e ≫ swap) ∧
      IsColimitDiagram (simplicialRightConeFunctor.map natSpine.ι ≫ (e ≫ swap)) ∧
      IsColimitDiagram (original ≫ swap) ∧
      simplicialRightConePoint.app (nerve (ULift.{0} ℕ)) ≫ (e ≫ swap) =
        SSet.yonedaEquiv.symm (nerveEquiv.symm (Codiscrete.mk true)) := by
  intro F stage
  let p := simplicialRightConeDiagram.app K ≫ original
  have hStage (i : ULift.{0} ℕ) :
      simplicialRightConeDiagram.app (F.obj i).left ≫ stage i = (F.obj i).hom ≫ p := by
    dsimp only [stage, p]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
    rfl
  obtain ⟨q, hq, hStages⟩ := exists_decomposition_extension F p stage hStage
    (fun i ↦ isColimitDiagram_codiscrete (stage i))
  obtain ⟨b, hb, hPrefix⟩ := exists_cone_over_prefix F q
    (fun i ↦ hStages i ▸ isColimitDiagram_codiscrete (stage i)) original hq
  let e := simplicialRightConeFunctor.map (nerveInclusion F) ≫ b
  have hPrefixImage : simplicialRightConeFunctor.map (prefixInclusion F) ≫ (b ≫ swap) =
      original ≫ swap :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ swap) hPrefix)
  have hNerveImage : simplicialRightConeFunctor.map (nerveInclusion F) ≫ (b ≫ swap) = e ≫ swap :=
    (Category.assoc _ _ _).symm
  have hCover := isRightAnodyne_nerveInclusion_natSkeletalDiagram K
  have hSeq : IsColimitDiagram e :=
    (isColimitDiagram_prefix_iff_nerve F q
      (fun i ↦ hStages i ▸ isColimitDiagram_codiscrete (stage i)) hCover b hb).1
      ((congrArg (IsColimitDiagram (K := K)) hPrefix).mpr (isColimitDiagram_codiscrete original))
  have hSpine : IsColimitDiagram (simplicialRightConeFunctor.map natSpine.ι ≫ e) :=
    (isCofinal_natSpine_ι.isColimitDiagram_reindex_iff e).2 hSeq
  have hSpineMap : simplicialRightConeFunctor.map natSpine.ι ≫ (e ≫ swap) =
      (simplicialRightConeFunctor.map natSpine.ι ≫ e) ≫ swap :=
    (Category.assoc _ _ _).symm
  have hSpineImage : IsColimitDiagram (simplicialRightConeFunctor.map natSpine.ι ≫ (e ≫ swap)) :=
    hSpineMap.symm ▸
      isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts closed_codiscrete
        swap_tests.1 swap_tests.2 (hasCardinalLT_natSpine Cardinal.aleph0_lt_aleph_one) _ hSpine
  have hSeqImage : IsColimitDiagram (e ≫ swap) :=
    (isCofinal_natSpine_ι.isColimitDiagram_reindex_iff (e ≫ swap)).1 hSpineImage
  have hCompareImage := isColimitDiagram_prefix_iff_nerve F (q ≫ swap)
    (fun i ↦ isColimitDiagram_codiscrete (coneMap F i ≫ (q ≫ swap))) hCover (b ≫ swap)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ swap) hb))
  have hOriginalImage : IsColimitDiagram (original ≫ swap) :=
    hPrefixImage ▸ hCompareImage.2 (hNerveImage.symm ▸ hSeqImage)
  have hqPrefix : prefixInclusion F ≫ q = CategoryTheory.nerveMap alternating :=
    hq.trans (nerveCoconeDiagram_inl cocone)
  refine ⟨q, b, FullKappaSmallColimitsExamples.ordinalNerve_not_hasDimensionLT,
    fun i ↦ ⟨hStages i, isColimitDiagram_codiscrete (stage i),
    (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ swap) (hStages i)), isColimitDiagram_codiscrete (stage i ≫ swap)⟩,
    hqPrefix, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ swap) hqPrefix),
    hb, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ swap) hb), hPrefix, hPrefixImage,
    hNerveImage, hSpineMap, hSeq, hSeqImage, hSpineImage, hOriginalImage, ?_⟩
  calc
    _ = simplicialRightConePoint.app (decompositionSSet F) ≫ (b ≫ swap) := by
      rw [← hNerveImage, ← Category.assoc]
      exact congrArg (· ≫ (b ≫ swap))
        (((simplicialRightConePoint.naturality (nerveInclusion F)).symm).trans
          (Category.id_comp _))
    _ = simplicialRightConePoint.app K ≫ (original ≫ swap) := by
      rw [← hPrefixImage, ← Category.assoc (simplicialRightConePoint.app K)]
      exact congrArg (· ≫ (b ≫ swap))
        ((Category.id_comp _).symm.trans (simplicialRightConePoint.naturality (prefixInclusion F)))
    _ = _ := original_postcomp_apex

end FullKappaSmallColimitPreservationExamples
