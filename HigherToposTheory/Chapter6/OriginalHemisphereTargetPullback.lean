module

import all HigherToposTheory.Chapter6.OriginalHemisphereTargetArrow
import all HigherToposTheory.Chapter2.BifibrationTerminalFactors

/-!
# Initial-chart target finality and strict restriction target edge

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678). On the initial
chart arrow `e₀ = chartArrow J (strictSliceNerveEdge (boundaryChartMap p q))`,
the strict target object `universalTarget p q i = (kanPostcompose (p ≫ q)).obj (strictHemisphereTarget p q i)`
is literally the strict pullback of `strictCotensor q (Upper i)` and
`strictCotensor (p ≫ q) (Equator i)` over `strictCotensor q (Equator i)`.
Comparing fixed-apex fibers via `jointPullback_iso` and gluing the upper
composition prism to `TargetArrow.familyArrowPrism` on `Equator i ⊗ Δ[1]`
constructs `exists_targetDoubleCone`, proving `initialTargetIdentity_isHFinal`
and `exists_initialRestrictionTargetEdge` for arbitrary degree `i : ℕ` without
terminality.
-/

open CategoryTheory Opposite Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

open KanSliceBaseChange SplitUniverseQuillen BifibrantSliceMappingComparison BifibrantSliceNerve

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

section StrictTargetPullback

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]

/-- Restricting a constant-base relative cotensor along any monomorphism is a
Kan fibration. -/
theorem fibration_relativeCotensorRestrict {A B : SSet.{u}} (a : A ⟶ B) [Mono a] :
    Fibration (relativeCotensorRestrict q a) := by
  let E := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom a q
  let R := relativeCotensor q A
  let l : R ⟶ E.pt := E.isPullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ constantFamily B Z)
    (by
      change pullback.fst ((ihom A).map q) (constantFamily A Z) ≫ (ihom A).map q =
        (pullback.snd _ _ ≫ constantFamily B Z) ≫ (pre a).app Z
      rw [Category.assoc, constantFamily_pre]
      exact pullback.condition)
  have hl₁ : l ≫ E.fst = pullback.fst _ _ := E.isPullback.lift_fst _ _ _
  have hl₂ : l ≫ E.snd = pullback.snd _ _ ≫ constantFamily B Z := E.isPullback.lift_snd _ _ _
  have hR : IsPullback l (pullback.snd _ _) E.snd (constantFamily B Z) := by
    apply IsPullback.of_right _ hl₂ E.isPullback
    rw [hl₁]
    exact IsPullback.of_hasPullback _ _
  let e := relativeCotensorRestrict q a
  have he₁ : e ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (pre a).app Y := pullback.lift_fst _ _ _
  have he₂ : e ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have he : pullback.fst ((ihom B).map q) (constantFamily B Z) ≫ E.π = e ≫ l := by
    apply E.hom_ext
    · rw [Category.assoc, Category.assoc, hl₁, he₁]
      exact congrArg (_ ≫ ·) E.π_fst
    · simp only [Category.assoc, E.π_snd, hl₂, ← Category.assoc e, he₂]
      exact pullback.condition
  have hE : IsPullback (pullback.fst _ _) e E.π l := by
    apply IsPullback.of_bot _ he hR
    rw [he₂, show E.π ≫ E.snd = (ihom B).map q from E.π_snd]
    exact IsPullback.of_hasPullback _ _
  let : Fibration E.π := fibration_pullbackObjObjπ E
  exact (fibration_iff _).2 ((fibrations _).of_isPullback hE (mem_fibrations _))

private abbrev targetFibrationPQ : Fibration (p ≫ q) :=
  (fibration_iff _).2 ((fibrations SSet.{u}).comp_mem _ _
    ((fibration_iff _).1 ‹Fibration p›) ((fibration_iff _).1 ‹Fibration q›))

/-- The strict hemisphere target object pushed to `KanSlice Z`. -/
abbrev universalTarget (i : ℕ) : KanSlice Z :=
  letI := targetFibrationPQ p q
  (kanPostcompose (p ≫ q)).obj (strictHemisphereTarget p q i)

private def targetUpperProj (i : ℕ) :
    (universalTarget p q i).val ⟶ (strictCotensor q (Upper i)).val :=
  Over.homMk (pullback.snd _ _) (by
    change pullback.snd _ _ ≫ cotensorBase q (Upper i) = strictEquatorBase p q i
    have h1 : strictUpperFamily p q i (𝟙 (liftedEquatorOver p q i)) ≫ q =
        snd (Upper i) _ ≫ strictEquatorBase p q i := by
      simpa only [Category.id_comp] using strictUpperFamily_base p q i (𝟙 (liftedEquatorOver p q i))
    have h2 : strictUpperFamily p q i (𝟙 (liftedEquatorOver p q i)) ≫ q =
        snd (Upper i) _ ≫ pullback.snd _ _ ≫ cotensorBase q (Upper i) := by
      change uncurry (𝟙 _ ≫ pullback.snd _ _ ≫ pullback.fst ((ihom (Upper i)).map q)
        (constantFamily (Upper i) Z)) ≫ q = _
      rw [Category.id_comp, ← uncurry_natural_right, Category.assoc, pullback.condition,
        ← Category.assoc, uncurry_natural_left, uncurry_constantFamily, whiskerLeft_snd_assoc]
      rfl
    have hboth := h2.symm.trans h1
    let pt : liftedEquatorOver p q i ⟶ Upper i :=
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (boundaryLastVertex i) ≫ equatorUpper i
    have hlft := congrArg (lift pt (𝟙 _) ≫ ·) hboth
    simpa only [lift_snd_assoc, Category.id_comp] using hlft)

omit [Fibration q] in
private theorem relativeCotensorRestrict_fst_eq {A B : SSet.{u}} (a : A ⟶ B) :
    relativeCotensorRestrict q a ≫ pullback.fst ((ihom A).map q) (constantFamily A Z) =
      pullback.fst ((ihom B).map q) (constantFamily B Z) ≫ (pre a).app Y :=
  pullback.lift_fst _ _ _

omit [Fibration q] in
private theorem relativeCotensorRestrict_snd_eq {A B : SSet.{u}} (a : A ⟶ B) :
    relativeCotensorRestrict q a ≫ pullback.snd ((ihom A).map q) (constantFamily A Z) =
      pullback.snd ((ihom B).map q) (constantFamily B Z) :=
  pullback.lift_snd _ _ _

private def targetEquatorProj (i : ℕ) :
    letI := targetFibrationPQ p q
    (universalTarget p q i).val ⟶ (strictCotensor (p ≫ q) (Equator i)).val :=
  letI := targetFibrationPQ p q
  Over.homMk
    (pullback.lift
      (pullback.fst ((ihom (Equator i)).map p)
        (pullback.fst ((ihom (Upper i)).map q) (constantFamily (Upper i) Z) ≫
          (pre (equatorUpper i)).app Y))
      (pullback.snd ((ihom (Equator i)).map p)
        (pullback.fst ((ihom (Upper i)).map q) (constantFamily (Upper i) Z) ≫
          (pre (equatorUpper i)).app Y) ≫
        pullback.snd ((ihom (Upper i)).map q) (constantFamily (Upper i) Z))
      (by
        rw [Functor.map_comp, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
          ← (pre (equatorUpper i)).naturality q, pullback.condition_assoc, constantFamily_pre,
          Category.assoc]))
    (by
      change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ pointCotensorNatIso.hom.app Z =
        strictEquatorBase p q i
      rw [pullback.lift_snd_assoc, Category.assoc]
      exact Over.w (targetUpperProj p q i))

private def targetUpperRestrict (i : ℕ) :
    (strictCotensor q (Upper i)).val ⟶ (strictCotensor q (Equator i)).val :=
  Over.homMk (relativeCotensorRestrict q (equatorUpper i)) (by
    change relativeCotensorRestrict q (equatorUpper i) ≫
        pullback.snd ((ihom (Equator i)).map q) (constantFamily (Equator i) Z) ≫
          pointCotensorNatIso.hom.app Z =
      pullback.snd ((ihom (Upper i)).map q) (constantFamily (Upper i) Z) ≫
        pointCotensorNatIso.hom.app Z
    rw [← Category.assoc, relativeCotensorRestrict_snd_eq])

private def targetEquatorPost (i : ℕ) :
    letI := targetFibrationPQ p q
    (strictCotensor (p ≫ q) (Equator i)).val ⟶ (strictCotensor q (Equator i)).val :=
  letI := targetFibrationPQ p q
  Over.homMk
    (pullback.lift
      (pullback.fst ((ihom (Equator i)).map (p ≫ q)) (constantFamily (Equator i) Z) ≫
        (ihom (Equator i)).map p)
      (pullback.snd ((ihom (Equator i)).map (p ≫ q)) (constantFamily (Equator i) Z))
      (by rw [Category.assoc, ← Functor.map_comp]; exact pullback.condition))
    (by
      change pullback.lift _ _ _ ≫
          pullback.snd ((ihom (Equator i)).map q) (constantFamily (Equator i) Z) ≫
            pointCotensorNatIso.hom.app Z =
        pullback.snd ((ihom (Equator i)).map (p ≫ q)) (constantFamily (Equator i) Z) ≫
          pointCotensorNatIso.hom.app Z
      rw [pullback.lift_snd_assoc])

private theorem targetUpperProj_left (i : ℕ) :
    (targetUpperProj p q i).left = pullback.snd _ _ := rfl

private theorem targetEquatorProj_fst (i : ℕ) :
    letI := targetFibrationPQ p q
    (targetEquatorProj p q i).left ≫
        pullback.fst ((ihom (Equator i)).map (p ≫ q)) (constantFamily (Equator i) Z) =
      pullback.fst ((ihom (Equator i)).map p)
        (pullback.fst ((ihom (Upper i)).map q) (constantFamily (Upper i) Z) ≫
          (pre (equatorUpper i)).app Y) :=
  pullback.lift_fst _ _ _

private theorem targetEquatorProj_snd (i : ℕ) :
    letI := targetFibrationPQ p q
    (targetEquatorProj p q i).left ≫
        pullback.snd ((ihom (Equator i)).map (p ≫ q)) (constantFamily (Equator i) Z) =
      pullback.snd ((ihom (Equator i)).map p)
        (pullback.fst ((ihom (Upper i)).map q) (constantFamily (Upper i) Z) ≫
          (pre (equatorUpper i)).app Y) ≫
        pullback.snd ((ihom (Upper i)).map q) (constantFamily (Upper i) Z) :=
  pullback.lift_snd _ _ _

private theorem targetUpperRestrict_left (i : ℕ) :
    (targetUpperRestrict q i).left = relativeCotensorRestrict q (equatorUpper i) := rfl

private theorem targetEquatorPost_fst (i : ℕ) :
    letI := targetFibrationPQ p q
    (targetEquatorPost p q i).left ≫
        pullback.fst ((ihom (Equator i)).map q) (constantFamily (Equator i) Z) =
      pullback.fst ((ihom (Equator i)).map (p ≫ q)) (constantFamily (Equator i) Z) ≫
        (ihom (Equator i)).map p :=
  pullback.lift_fst _ _ _

private theorem targetEquatorPost_snd (i : ℕ) :
    letI := targetFibrationPQ p q
    (targetEquatorPost p q i).left ≫
        pullback.snd ((ihom (Equator i)).map q) (constantFamily (Equator i) Z) =
      pullback.snd ((ihom (Equator i)).map (p ≫ q)) (constantFamily (Equator i) Z) :=
  pullback.lift_snd _ _ _

private theorem targetStrict_isPullback (A : KanSlice Z) (i : ℕ) :
    letI := targetFibrationPQ p q
    IsPullback (L.map (strictEnrichedPostcompose A.val (targetUpperProj p q i)))
      (L.map (strictEnrichedPostcompose A.val (targetEquatorProj p q i)))
      (L.map (strictEnrichedPostcompose A.val (targetUpperRestrict q i)))
      (L.map (strictEnrichedPostcompose A.val (targetEquatorPost p q i))) := by
  let : Fibration (p ≫ q) := targetFibrationPQ p q
  apply IsPullback.map
  apply IsPullback.mk'
  · apply jointPost_ext A
    rw [jointPost, jointPost, Over.comp_left, Over.comp_left]
    have h (U V : Over Z) (r : U ⟶ V) :
        sliceSimplicialMappingHomEquiv _ _ _ (strictEnrichedPostcompose A.val r) =
          sliceSimplicialMappingHomEquiv _ _ _ (𝟙 _) ≫ r := by
      simpa only [Category.id_comp] using jointPost A r (𝟙 _)
    rw [h, h, Over.comp_left, Over.comp_left, Category.assoc, Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, targetUpperRestrict_left, relativeCotensorRestrict_fst_eq,
        targetUpperProj_left, targetEquatorPost_fst, ← Category.assoc (targetEquatorProj p q i).left,
        targetEquatorProj_fst]
      exact pullback.condition.symm
    · rw [Category.assoc, Category.assoc, targetUpperRestrict_left, relativeCotensorRestrict_snd_eq,
        targetUpperProj_left, targetEquatorPost_snd, targetEquatorProj_snd]
  · intro T f g hu hl
    apply jointPost_ext A
    apply pullback.hom_ext
    · have h := congrArg (fun x => (sliceSimplicialMappingHomEquiv _ _ _ x).left ≫
          pullback.fst ((ihom (Equator i)).map (p ≫ q)) (constantFamily (Equator i) Z)) hl
      simpa only [jointPost, Over.comp_left, Category.assoc, targetEquatorProj_fst] using h
    · simpa only [jointPost, Over.comp_left, targetUpperProj_left] using! congrArg
        (fun x => (sliceSimplicialMappingHomEquiv _ _ _ x).left) hu
  · intro T f g h
    let u := sliceSimplicialMappingHomEquiv _ _ _ f
    let e := sliceSimplicialMappingHomEquiv _ _ _ g
    have hcomm : u.left ≫ (targetUpperRestrict q i).left = e.left ≫ (targetEquatorPost p q i).left := by
      simpa only [jointPost, Over.comp_left] using! congrArg
        (fun x => (sliceSimplicialMappingHomEquiv _ _ _ x).left) h
    have hfst : (e.left ≫ pullback.fst _ _) ≫ (ihom (Equator i)).map p =
        u.left ≫ pullback.fst _ _ ≫ (pre (equatorUpper i)).app Y := by
      have h1 := congrArg (· ≫ pullback.fst ((ihom (Equator i)).map q) (constantFamily (Equator i) Z)) hcomm
      rw [Category.assoc, Category.assoc, targetUpperRestrict_left, relativeCotensorRestrict_fst_eq,
        targetEquatorPost_fst] at h1
      exact h1.symm
    let m : (sliceSimplicialTensor Z T).obj A.val ⟶ (universalTarget p q i).val :=
      Over.homMk (pullback.lift (e.left ≫ pullback.fst _ _) u.left hfst) (by
        have hw := Over.w (targetUpperProj p q i)
        change pullback.lift _ _ hfst ≫ (universalTarget p q i).val.hom = _
        rw [← hw, ← Category.assoc]
        change (pullback.lift _ _ hfst ≫ pullback.snd _ _) ≫ _ = _
        rw [pullback.lift_snd]
        exact Over.w u)
    refine ⟨(sliceSimplicialMappingHomEquiv _ _ _).symm m, ?_, ?_⟩
    · apply jointPost_ext A
      rw [jointPost, Equiv.apply_symm_apply, Over.comp_left, targetUpperProj_left]
      exact pullback.lift_snd _ _ hfst
    · apply jointPost_ext A
      rw [jointPost, Equiv.apply_symm_apply, Over.comp_left]
      apply pullback.hom_ext
      · rw [Category.assoc, targetEquatorProj_fst]
        exact pullback.lift_fst _ _ hfst
      · rw [Category.assoc, targetEquatorProj_snd]
        change (pullback.lift _ _ hfst ≫ pullback.snd _ _) ≫ _ = _
        rw [pullback.lift_snd]
        have h2 := congrArg (· ≫ pullback.snd ((ihom (Equator i)).map q) (constantFamily (Equator i) Z)) hcomm
        rw [Category.assoc, Category.assoc, targetUpperRestrict_left, relativeCotensorRestrict_snd_eq,
          targetEquatorPost_snd] at h2
        exact h2

end StrictTargetPullback

section FatTargetFiber

variable {D : SSet.{u}} {x y : D _⦋0⦌} (e : Edge x y) (i : ℕ) (a : D _⦋0⦌)

abbrev targetApex : fatHemisphereTarget e i ⟶ D :=
  fatTargetUpper e i ≫ fatOvercategoryProjection _

private theorem targetApex_eq_equator :
    targetApex e i = fatTargetEquator e i ≫ fatOvercategoryProjection _ := by
  have h1 : (equatorUp (y := y) i) ≫ fatOvercategoryProjection _ = fatOvercategoryProjection _ :=
    fatOvercategoryChange_projection _ _ _ _
  have h2 : (fatCylinderTop e (Equator i)) ≫ fatOvercategoryProjection _ =
      fatOvercategoryProjection _ :=
    fatOvercategoryChange_projection _ _ _ _
  rw [targetApex, ← h1, ← Category.assoc, pullback.condition, Category.assoc, h2]

def targetConeFiberIso :
    fatOvercategoryFiber (targetDiagram e i) (pointClass a) ≅
      pullback (targetApex e i) (pointClass a) where
  hom := kanPullbackMapOver (targetConeIso e i).hom (by
    change targetSplit e i ≫ fatTargetUpper e i ≫ fatOvercategoryProjection _ = _
    rw [targetSplit, fatTargetUpper, pullback.lift_fst_assoc, fatRestrict,
      fatOvercategoryChange_projection, Category.comp_id]) _
  inv := kanPullbackMapOver (targetConeIso e i).inv (by
    have ha : (targetConeIso e i).hom ≫ targetApex e i = fatOvercategoryProjection _ := by
      change targetSplit e i ≫ fatTargetUpper e i ≫ fatOvercategoryProjection _ = _
      rw [targetSplit, fatTargetUpper, pullback.lift_fst_assoc, fatRestrict,
        fatOvercategoryChange_projection, Category.comp_id]
    rw [← ha, Iso.inv_hom_id_assoc]) _
  hom_inv_id := by
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [kanPullbackMapOver, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [kanPullbackMapOver, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

private def targetFiberUpper :
    pullback (targetApex e i) (pointClass a) ⟶
      fatOvercategoryFiber (SSet.const y : Upper i ⟶ D) (pointClass a) :=
  kanPullbackMapOver (p := targetApex e i) (fatTargetUpper e i) rfl _

private def targetFiberEquator :
    pullback (targetApex e i) (pointClass a) ⟶
      fatOvercategoryFiber (cylinderDiagram e (Equator i)) (pointClass a) :=
  kanPullbackMapOver (fatTargetEquator e i) (targetApex_eq_equator e i).symm _

private abbrev targetCylinderTopFiber :=
  fatOvercategoryFiberRestrictTo (cylinderDiagram e (Equator i))
    (SSet.ι₁ : Equator i ⟶ Equator i ⊗ (Δ[1] : SSet.{u}))
    (SSet.const y) (cylinderDiagram_top e (Equator i)) (pointClass a)

private theorem targetFiber_isPullback :
    IsPullback (targetFiberUpper e i a) (targetFiberEquator e i a)
      (constantFatOverFiberRestrict (equatorUpper i) a y)
      (targetCylinderTopFiber e i a) := by
  apply IsPullback.mk'
  · apply jointFiber_ext a
    dsimp only [targetFiberUpper, targetFiberEquator, targetCylinderTopFiber,
      constantFatOverFiberRestrict, fatOvercategoryFiberRestrictTo, kanPullbackMapOver]
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    exact congrArg (_ ≫ ·) (pullback.condition (f := equatorUp (y := y) i)
      (g := fatCylinderTop e (Equator i)))
  · intro T f g hu hl
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    apply pullback.hom_ext
    · simpa only [targetFiberUpper, kanPullbackMapOver, Category.assoc, pullback.lift_fst]
        using congrArg (· ≫ pullback.fst _ _) hu
    · simpa only [targetFiberEquator, kanPullbackMapOver, Category.assoc, pullback.lift_fst]
        using congrArg (· ≫ pullback.fst _ _) hl
  · intro T f g h
    have hw : (f ≫ pullback.fst _ _) ≫ equatorUp (y := y) i =
        (g ≫ pullback.fst _ _) ≫ fatCylinderTop e (Equator i) := by
      simpa only [constantFatOverFiberRestrict, targetCylinderTopFiber,
        fatOvercategoryFiberRestrictTo, kanPullbackMapOver, Category.assoc, pullback.lift_fst]
        using! congrArg (· ≫ pullback.fst _ _) h
    let l := pullback.lift _ _ hw
    have hl : l ≫ targetApex e i = (f ≫ pullback.snd _ _) ≫ pointClass a := by
      unfold l
      rw [targetApex, fatTargetUpper, pullback.lift_fst_assoc, Category.assoc,
        pullback.condition, Category.assoc]
    refine ⟨pullback.lift _ _ hl, ?_, ?_⟩
    · apply jointFiber_ext a
      simp only [targetFiberUpper, kanPullbackMapOver, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, l, fatTargetUpper]
    · apply jointFiber_ext a
      simp only [targetFiberEquator, kanPullbackMapOver, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, l, fatTargetEquator, pullback.lift_snd]

private theorem leftAnodyne_ι₀ (K : SSet.{u}) :
    leftAnodyneExtensions (SSet.ι₀ : K ⟶ K ⊗ (Δ[1] : SSet.{u})) := by
  have h1 : leftAnodyneExtensions (stdSimplex.δ (1 : Fin 2) ▷ K) :=
    leftAnodyne_initial_whiskerRight K
  let isoL : K ≅ (Δ[0] : SSet.{u}) ⊗ K :=
    { hom := lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K)
      inv := snd (Δ[0] : SSet.{u}) K
      hom_inv_id := lift_snd _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp }
  let e : Arrow.mk (SSet.ι₀ : K ⟶ K ⊗ (Δ[1] : SSet.{u})) ≅
      Arrow.mk (stdSimplex.δ (1 : Fin 2) ▷ K) :=
    Arrow.isoMk isoL (β_ K (Δ[1] : SSet.{u})) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [isoL, stdSimplex.δ_one_eq_const, SSet.comp_const]
      · simp [isoL])
  exact (leftFibrations.llp.arrow_mk_iso_iff e).2 h1

private theorem cylinderDiagram_bottom (K : SSet.{u}) :
    (SSet.ι₀ : K ⟶ K ⊗ (Δ[1] : SSet.{u})) ≫ cylinderDiagram e K = SSet.const x := by
  rw [cylinderDiagram, SSet.ι₀_snd_assoc]
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from K), Category.assoc,
    ← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]

private theorem targetCylinderFirst_trivial [D.Quasicategory] :
    let : Mono (SSet.ι₀ : Equator.{u} i ⟶ Equator.{u} i ⊗ (Δ[1] : SSet.{u})) :=
      mono_of_mono_fac (SSet.ι₀_fst (Equator.{u} i))
    trivialKanFibrations (fatOvercategoryFiberRestrictTo (cylinderDiagram e (Equator i))
      (SSet.ι₀ : Equator i ⟶ Equator i ⊗ (Δ[1] : SSet.{u}))
      (SSet.const x) (cylinderDiagram_bottom e (Equator i)) (pointClass a)) := by
  let : Mono (SSet.ι₀ : Equator.{u} i ⟶ Equator.{u} i ⊗ (Δ[1] : SSet.{u})) :=
    mono_of_mono_fac (SSet.ι₀_fst (Equator.{u} i))
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact rlp_fatOvercategoryFiberRestrict_of_leftAnodyne _ (leftAnodyne_ι₀ (Equator i)) _ _ _ _

end FatTargetFiber

section TargetComparisonEquivalence

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (A : KanSlice Z) (i : ℕ) {D : SSet.{u+1}} (J : nerve Z ⟶ D)

abbrev targetChartEdge := chartArrow J (strictSliceNerveEdge (boundaryChartMap p q))

private def targetUpperFamily :
    largeHom A (strictCotensor q (Upper i)) ⟶
      fatOvercategoryFiber (SSet.const (chartVertex J (midBoundaryObj q)) : Upper i ⟶ D)
        (pointClass (chartVertex J A)) :=
  letI := jointRelabel_iso (uliftStdIso.{u,u+1} ⦋i+1⦌)
    (chartVertex J A) (chartVertex J (midBoundaryObj q))
  strictCotensorProbeFatFamily q (Upper i) A J ≫
    inv (constantFatOverFiberRestrict (uliftStdIso.{u,u+1} ⦋i+1⦌).hom _ _)

private def targetEquatorYFamily :
    largeHom A (strictCotensor q (Equator i)) ⟶
      fatOvercategoryFiber (SSet.const (chartVertex J (midBoundaryObj q)) : Equator i ⟶ D)
        (pointClass (chartVertex J A)) :=
  letI := jointRelabel_iso (equatorUniverseIso i)
    (chartVertex J A) (chartVertex J (midBoundaryObj q))
  strictCotensorProbeFatFamily q (Equator i) A J ≫
    inv (constantFatOverFiberRestrict (equatorUniverseIso i).hom _ _)

private def targetEquatorXFamily :
    letI := targetFibrationPQ p q
    largeHom A (strictCotensor (p ≫ q) (Equator i)) ⟶
      fatOvercategoryFiber (SSet.const (chartVertex J (preBoundaryObj p q)) : Equator i ⟶ D)
        (pointClass (chartVertex J A)) :=
  letI := targetFibrationPQ p q
  letI := jointRelabel_iso (equatorUniverseIso i)
    (chartVertex J A) (chartVertex J (preBoundaryObj p q))
  strictCotensorProbeFatFamily (p ≫ q) (Equator i) A J ≫
    inv (constantFatOverFiberRestrict (equatorUniverseIso i).hom _ _)

private def targetCylinderFamily :
    letI := targetFibrationPQ p q
    largeHom A (strictCotensor (p ≫ q) (Equator i)) ⟶
      fatOvercategoryFiber (cylinderDiagram (targetChartEdge p q J) (Equator i))
        (pointClass (chartVertex J A)) :=
  letI := targetFibrationPQ p q
  let g_id := (β_ (sliceEnrichedMapping A.val (strictCotensor (p ≫ q) (Equator i)).val)
      (Equator i)).hom ≫
    uncurry ((relativeCotensorMappingIso (p ≫ q) (Equator i) A.val).hom)
  pullback.lift
    (coherentLiftClassifier (A := A) J (strictSliceNerveEdge (boundaryChartMap p q))
      (liftEnrichedFamily (equatorUniverseIso i) g_id))
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [fatOvercategoryProjection_homEquiv, coherentLiftClassifier, Equiv.apply_symm_apply,
        pointClass, SSet.comp_const]
      dsimp only [ArrowExtensionPrism.extension]
      rw [fatJoin.inl_desc])

private theorem relativeCotensor_uncurry_left {X' Z' T : SSet.{u}} (f : X' ⟶ Z') [Fibration f]
    (K : SSet.{u}) (A : KanSlice Z') (μ : T ⟶ sliceEnrichedMapping A.val (strictCotensor f K).val) :
    (sliceSimplicialMappingHomEquiv A.val (fibrationObject f).val (T ⊗ K)
      ((β_ T K).hom ≫ uncurry (μ ≫ (relativeCotensorMappingIso f K A.val).hom))).left =
      familyReorder A.val.left T K ≫
        uncurry ((sliceSimplicialMappingHomEquiv A.val (strictCotensor f K).val T μ).left ≫
          pullback.fst ((ihom K).map f) (constantFamily K Z')) := by
  rw [sliceSimplicialMappingHomEquiv_comp_parameter, Over.comp_left,
    relativeCotensorMappingIso_probe, strictCotensorFamily_product, uncurry_natural_left]
  have hr : familyReorder A.val.left T K ≫
      (K ◁ (sliceSimplicialMappingHomEquiv A.val (strictCotensor f K).val T μ).left) =
      (sliceSimplicialTensorMap (𝟙 A.val) (β_ T K).hom).left ≫
        lift ((A.val.left ◁ snd K T) ≫
          (sliceSimplicialMappingHomEquiv A.val (strictCotensor f K).val T μ).left)
          (snd A.val.left (K ⊗ T) ≫ fst K T) ≫ (β_ (relativeCotensor f K) K).hom := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro pt
    rfl
  rw [← Category.assoc (familyReorder _ _ _), hr, Category.assoc, Category.assoc]

private theorem targetCylinderFamily_first :
    letI := targetFibrationPQ p q
    targetCylinderFamily p q A i J ≫
      fatOvercategoryFiberRestrictTo (cylinderDiagram (targetChartEdge p q J) (Equator i))
        (SSet.ι₀ : Equator i ⟶ Equator i ⊗ (Δ[1] : SSet.{u+1}))
        (SSet.const (chartVertex J (preBoundaryObj p q)))
        (cylinderDiagram_bottom (targetChartEdge p q J) (Equator i))
        (pointClass (chartVertex J A)) =
      targetEquatorXFamily p q A i J := by
  let : Fibration (p ≫ q) := targetFibrationPQ p q
  let : IsIso (constantFatOverFiberRestrict (equatorUniverseIso i).hom
      (chartVertex J A) (chartVertex J (preBoundaryObj p q))) :=
    jointRelabel_iso (equatorUniverseIso i) _ _
  apply (cancel_mono (constantFatOverFiberRestrict (equatorUniverseIso i).hom
    (chartVertex J A) (chartVertex J (preBoundaryObj p q)))).1
  have hrhs : targetEquatorXFamily p q A i J ≫
      constantFatOverFiberRestrict (equatorUniverseIso i).hom
        (chartVertex J A) (chartVertex J (preBoundaryObj p q)) =
      strictCotensorProbeFatFamily (p ≫ q) (Equator i) A J := by
    dsimp only [targetEquatorXFamily]
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [hrhs]
  have hbot : (SSet.ι₀ : Equator i ⟶ Equator i ⊗ (Δ[1] : SSet.{u+1})) ≫
      cylinderDiagram (targetChartEdge p q J) (Equator i) =
      SSet.const (chartVertex J (fibrationObject (p ≫ q))) :=
    cylinderDiagram_bottom (targetChartEdge p q J) (Equator i)
  have hprobe :=
    fixedSphere_probe (p ≫ q) J A (equatorUniverseIso i)
      (targetCylinderFamily p q A i J ≫
        fatOvercategoryFiberRestrictTo (cylinderDiagram (targetChartEdge p q J) (Equator i))
          (SSet.ι₀ : Equator i ⟶ Equator i ⊗ (Δ[1] : SSet.{u+1}))
          (SSet.const (chartVertex J (fibrationObject (p ≫ q))))
          hbot
          (pointClass (chartVertex J A))) (𝟙 _) (by
        rw [Category.assoc, fatOvercategoryFiberRestrictTo, kanPullbackMapOver, pullback.lift_fst,
          ← Category.assoc, targetCylinderFamily, pullback.lift_fst]
        apply (fatOvercategoryHomEquiv _ _).injective
        apply Subtype.ext
        rw [Category.id_comp, fatRestrict_probe (SSet.ι₀ : Equator i ⟶ Equator i ⊗ Δ[1]) hbot]
        let l := liftEnrichedFamily (equatorUniverseIso i)
          ((β_ (sliceEnrichedMapping A.val (strictCotensor (p ≫ q) (Equator i)).val)
            (Equator i)).hom ≫
            uncurry (relativeCotensorMappingIso (p ≫ q) (Equator i) A.val).hom)
        have h1 : (fatOvercategoryHomEquiv _ _
            (coherentLiftClassifier (V := C Z) (A := A) J
              (strictSliceNerveEdge (boundaryChartMap p q)) l)).val =
            (coherentArrowExtensionPrism J (strictSliceNerveEdge (boundaryChartMap p q))).extension l :=
          congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        have h2 : (fatOvercategoryHomEquiv _ _
            (coherentFamilyClassifier (V := C Z) (A := A) (C := preBoundaryObj p q) J l)).val =
            coherentFamilyCone (A := A) (C := preBoundaryObj p q) J l :=
          congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        refine (congrArg (fatJoin.map (𝟙 _) SSet.ι₀ ≫ ·) h1).trans (Eq.trans ?_ h2.symm)
        apply fatJoin.hom_ext
        · dsimp only [ArrowExtensionPrism.extension, coherentFamilyCone]
          rw [fatJoin.inl_map_assoc, Category.id_comp, fatJoin.inl_desc, fatJoin.inl_desc]
        · dsimp only [coherentFamilyCone]
          rw [fatJoin.cylinder_desc]
          exact coherentArrowExtension_first J (strictSliceNerveEdge (boundaryChartMap p q)) l
        · dsimp only [ArrowExtensionPrism.extension, coherentFamilyCone]
          rw [fatJoin.inr_map_assoc, fatJoin.inr_desc, fatJoin.inr_desc]
          have hsrc : stdSimplex.δ (1 : Fin 2) ≫
              (strictSliceNerveEdge (boundaryChartMap p q)).val =
              SSet.const ((coherentNerveVertexEquiv (C Z)).symm (preBoundaryObj p q)) := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_const]
            apply (coherentNerveVertexEquiv (C Z)).injective
            rw [Equiv.apply_symm_apply]
            exact (strictSliceNerveEdge (boundaryChartMap p q)).property.1
          rw [SSet.ι₀_snd_assoc, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from (Equator i)),
            Category.assoc, ← stdSimplex.δ_one_eq_const,
            ← Category.assoc (stdSimplex.δ (1 : Fin 2))
              (strictSliceNerveEdge (boundaryChartMap p q)).val J,
            hsrc, SSet.const_comp, SSet.comp_const])
  rw [L.map_id, Category.id_comp] at hprobe
  exact hprobe

private theorem targetCylinderFamily_top :
    letI := targetFibrationPQ p q
    targetCylinderFamily p q A i J ≫
      targetCylinderTopFiber (targetChartEdge p q J) i (chartVertex J A) =
      L.map (strictEnrichedPostcompose A.val (targetEquatorPost p q i)) ≫
        targetEquatorYFamily q A i J := by
  let : Fibration (p ≫ q) := targetFibrationPQ p q
  let : IsIso (constantFatOverFiberRestrict (equatorUniverseIso i).hom
      (chartVertex J A) (chartVertex J (midBoundaryObj q))) :=
    jointRelabel_iso (equatorUniverseIso i) _ _
  apply (cancel_mono (constantFatOverFiberRestrict (equatorUniverseIso i).hom
    (chartVertex J A) (chartVertex J (midBoundaryObj q)))).1
  have hrhs : (L.map (strictEnrichedPostcompose A.val (targetEquatorPost p q i)) ≫
      targetEquatorYFamily q A i J) ≫
      constantFatOverFiberRestrict (equatorUniverseIso i).hom
        (chartVertex J A) (chartVertex J (midBoundaryObj q)) =
      L.map (strictEnrichedPostcompose A.val (targetEquatorPost p q i)) ≫
        strictCotensorProbeFatFamily q (Equator i) A J := by
    dsimp only [targetEquatorYFamily]
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [hrhs]
  refine fixedSphere_probe q J A (equatorUniverseIso i) _
    (strictEnrichedPostcompose A.val (targetEquatorPost p q i)) ?_
  rw [Category.assoc, targetCylinderTopFiber, fatOvercategoryFiberRestrictTo, kanPullbackMapOver,
    pullback.lift_fst, ← Category.assoc, targetCylinderFamily, pullback.lift_fst,
    coherentLiftClassifier_top]
  congr 1
  rw [liftEnrichedFamily, liftEnrichedFamily, ← Category.assoc, ← Category.assoc]
  rw [← liftEnrichedPostcompose (A := A) (U := preBoundaryObj p q) (V := midBoundaryObj q)]
  rw [Category.assoc, ← Functor.map_comp]
  have hfam : ((β_ (sliceEnrichedMapping A.val (strictCotensor (p ≫ q) (Equator i)).val)
        (Equator i)).hom ≫
        uncurry (relativeCotensorMappingIso (p ≫ q) (Equator i) A.val).hom) ≫
        strictEnrichedPostcompose A.val (boundaryChartMap p q) =
      (β_ (sliceEnrichedMapping A.val (strictCotensor (p ≫ q) (Equator i)).val) (Equator i)).hom ≫
        uncurry (strictEnrichedPostcompose A.val (targetEquatorPost p q i) ≫
          (relativeCotensorMappingIso q (Equator i) A.val).hom) := by
    apply jointPost_ext A
    rw [jointPost, Over.comp_left]
    have hl := relativeCotensor_uncurry_left (p ≫ q) (Equator i) A (𝟙 _)
    rw [Category.id_comp] at hl
    have hr := relativeCotensor_uncurry_left q (Equator i) A
      (strictEnrichedPostcompose A.val (targetEquatorPost p q i))
    change (sliceSimplicialMappingHomEquiv A.val (fibrationObject (p ≫ q)).val _ _).left ≫ p =
      (sliceSimplicialMappingHomEquiv A.val (fibrationObject q).val _ _).left
    rw [hl, hr, Category.assoc, ← uncurry_natural_right,
      ← Category.id_comp (strictEnrichedPostcompose A.val (targetEquatorPost p q i)),
      jointPost, Over.comp_left]
    congr 1
    apply congrArg uncurry
    rw [Category.assoc, Category.assoc, targetEquatorPost_fst]
  exact congrArg (_ ≫ L.map ·) hfam

private theorem targetUpperFamily_restrict :
    targetUpperFamily q A i J ≫
      constantFatOverFiberRestrict (equatorUpper i) (chartVertex J A)
        (chartVertex J (midBoundaryObj q)) =
      L.map (strictEnrichedPostcompose A.val (targetUpperRestrict q i)) ≫
        targetEquatorYFamily q A i J := by
  let : IsIso (constantFatOverFiberRestrict (uliftStdIso.{u,u+1} ⦋i+1⦌).hom
      (chartVertex J A) (chartVertex J (midBoundaryObj q))) :=
    jointRelabel_iso (uliftStdIso.{u,u+1} ⦋i+1⦌) _ _
  let : IsIso (constantFatOverFiberRestrict (equatorUniverseIso i).hom
      (chartVertex J A) (chartVertex J (midBoundaryObj q))) :=
    jointRelabel_iso (equatorUniverseIso i) _ _
  apply (cancel_mono (constantFatOverFiberRestrict (equatorUniverseIso i).hom
    (chartVertex J A) (chartVertex J (midBoundaryObj q)))).1
  have hrhs : (L.map (strictEnrichedPostcompose A.val (targetUpperRestrict q i)) ≫
      targetEquatorYFamily q A i J) ≫
      constantFatOverFiberRestrict (equatorUniverseIso i).hom
        (chartVertex J A) (chartVertex J (midBoundaryObj q)) =
      L.map (strictEnrichedPostcompose A.val (targetUpperRestrict q i)) ≫
        strictCotensorProbeFatFamily q (Equator i) A J := by
    dsimp only [targetEquatorYFamily]
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [hrhs]
  refine fixedSphere_probe q J A (equatorUniverseIso i) _
    (strictEnrichedPostcompose A.val (targetUpperRestrict q i)) ?_
  rw [Category.assoc, constantFatOverFiberRestrict, kanPullbackMapOver, pullback.lift_fst,
    ← Category.assoc]
  have hup : targetUpperFamily q A i J ≫ pullback.fst _ _ =
      coherentFamilyClassifier (V := C Z) (A := A) (C := midBoundaryObj q) J
        (liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌)
          ((β_ _ (Upper i)).hom ≫ uncurry (relativeCotensorMappingIso q (Upper i) A.val).hom)) := by
    have hp := fixedSphere_probe q J A (uliftStdIso.{u,u+1} ⦋i+1⦌)
      (pullback.lift (coherentFamilyClassifier (V := C Z) (A := A) (C := midBoundaryObj q) J
        (liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌)
          ((β_ _ (Upper i)).hom ≫ uncurry (relativeCotensorMappingIso q (Upper i) A.val).hom)))
        (stdSimplex.isTerminalObj₀.from _) (by rw [jointFamily_apex, SSet.comp_const]))
      (𝟙 _) (pullback.lift_fst _ _ _)
    rw [L.map_id, Category.id_comp] at hp
    have heq : pullback.lift (coherentFamilyClassifier (V := C Z) (A := A) (C := midBoundaryObj q) J
        (liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌)
          ((β_ _ (Upper i)).hom ≫ uncurry (relativeCotensorMappingIso q (Upper i) A.val).hom)))
        (stdSimplex.isTerminalObj₀.from _) (by rw [jointFamily_apex, SSet.comp_const]) =
        targetUpperFamily q A i J := by
      apply (cancel_mono (constantFatOverFiberRestrict (uliftStdIso.{u,u+1} ⦋i+1⦌).hom
        (chartVertex J A) (chartVertex J (midBoundaryObj q)))).1
      rw [hp]
      dsimp only [targetUpperFamily]
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← heq, pullback.lift_fst]
  rw [hup, constantFatOverChange, coherentFamilyClassifier_restrict,
    liftEnrichedFamily_restrict _ _ _ _ (equatorUniverseIso_upper i)]
  congr 1
  have hfam : (_ ◁ equatorUpper i) ≫
        ((β_ (sliceEnrichedMapping A.val (strictCotensor q (Upper i)).val) (Upper i)).hom ≫
          uncurry (relativeCotensorMappingIso q (Upper i) A.val).hom) =
      (β_ (sliceEnrichedMapping A.val (strictCotensor q (Upper i)).val) (Equator i)).hom ≫
        uncurry (strictEnrichedPostcompose A.val (targetUpperRestrict q i) ≫
          (relativeCotensorMappingIso q (Equator i) A.val).hom) := by
    apply jointPost_ext A
    rw [sliceSimplicialMappingHomEquiv_comp_parameter, Over.comp_left]
    have hl := relativeCotensor_uncurry_left q (Upper i) A (𝟙 _)
    rw [Category.id_comp] at hl
    have hr' := relativeCotensor_uncurry_left q (Equator i) A
      (strictEnrichedPostcompose A.val (targetUpperRestrict q i))
    change (sliceSimplicialTensorMap (𝟙 A.val) (_ ◁ equatorUpper i)).left ≫
        (sliceSimplicialMappingHomEquiv A.val (fibrationObject q).val _ _).left =
      (sliceSimplicialMappingHomEquiv A.val (fibrationObject q).val _ _).left
    rw [hl, hr',
      ← Category.id_comp (strictEnrichedPostcompose A.val (targetUpperRestrict q i)),
      jointPost, Over.comp_left, Category.assoc]
    let T := sliceEnrichedMapping A.val (strictCotensor q (Upper i)).val
    have hr : (sliceSimplicialTensorMap (𝟙 A.val) (T ◁ equatorUpper i)).left ≫
        familyReorder A.val.left T (Upper i) =
        familyReorder A.val.left T (Equator i) ≫ (equatorUpper i ▷ _) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro pt; rfl
    rw [← Category.assoc (α_ A.val.left T (Upper i)).inv,
      ← Category.assoc (sliceSimplicialTensorMap (𝟙 A.val) (T ◁ equatorUpper i)).left]
    change (_ ≫ familyReorder A.val.left T (Upper i)) ≫ _ = _
    rw [hr, Category.assoc, ← uncurry_familyRestrict]
    congr 1
    apply congrArg uncurry
    rw [Category.assoc, Category.assoc, targetUpperRestrict_left, relativeCotensorRestrict_fst_eq]
    rfl
  exact congrArg (liftEnrichedFamily (equatorUniverseIso i)) hfam

abbrev targetIdProbe :
    A.val.left ⊗ sliceEnrichedMapping A.val (universalTarget p q i).val ⟶
      liftedEquatorOver p q i :=
  (sliceSimplicialMappingHomEquiv A.val (universalTarget p q i).val _ (𝟙 _)).left

theorem targetIdProbe_base :
    targetIdProbe p q A i ≫ strictEquatorBase p q i = fst _ _ ≫ A.val.hom :=
  Over.w (sliceSimplicialMappingHomEquiv A.val (universalTarget p q i).val _ (𝟙 _))

def targetSourceFamily :
    largeHom A (universalTarget p q i) ⟶ fatHemisphereTarget (targetChartEdge p q J) i :=
  let e_ch := strictSliceNerveEdge (boundaryChartMap p q)
  let l := liftEnrichedFamily (equatorUniverseIso i)
    (strictEquatorEnriched p q A i (targetIdProbe p q A i) (targetIdProbe_base p q A i))
  let g := liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌)
    (strictUpperEnriched p q A i (targetIdProbe p q A i) (targetIdProbe_base p q A i))
  coherentHemisphereTarget J e_ch i l g (by
    change (L.obj _ ◁ equatorUpper i) ≫ g = _
    dsimp only [l, g]
    rw [liftEnrichedFamily_restrict _ _ _ _ (equatorUniverseIso_upper i),
      strictEquatorEnriched_compatible, liftEnrichedFamily, liftEnrichedFamily,
      Functor.map_comp, Category.assoc, Category.assoc, liftEnrichedPostcompose])

def targetFixedComparison :
    largeHom A (universalTarget p q i) ⟶
      pullback (targetApex (targetChartEdge p q J) i) (pointClass (chartVertex J A)) :=
  pullback.lift (targetSourceFamily p q A i J) (stdSimplex.isTerminalObj₀.from _) (by
    rw [targetApex, targetSourceFamily, coherentHemisphereTarget, fatTargetUpper,
      pullback.lift_fst_assoc, jointFamily_apex, pointClass, SSet.comp_const])

private theorem targetComparison_upper :
    targetFixedComparison p q A i J ≫ targetFiberUpper (targetChartEdge p q J) i (chartVertex J A) =
      L.map (strictEnrichedPostcompose A.val (targetUpperProj p q i)) ≫ targetUpperFamily q A i J := by
  let : IsIso (constantFatOverFiberRestrict (uliftStdIso.{u,u+1} ⦋i+1⦌).hom
      (chartVertex J A) (chartVertex J (midBoundaryObj q))) :=
    jointRelabel_iso (uliftStdIso.{u,u+1} ⦋i+1⦌) _ _
  apply (cancel_mono (constantFatOverFiberRestrict (uliftStdIso.{u,u+1} ⦋i+1⦌).hom
    (chartVertex J A) (chartVertex J (midBoundaryObj q)))).1
  have hrhs : (L.map (strictEnrichedPostcompose A.val (targetUpperProj p q i)) ≫
      targetUpperFamily q A i J) ≫
      constantFatOverFiberRestrict (uliftStdIso.{u,u+1} ⦋i+1⦌).hom
        (chartVertex J A) (chartVertex J (midBoundaryObj q)) =
      L.map (strictEnrichedPostcompose A.val (targetUpperProj p q i)) ≫
        strictCotensorProbeFatFamily q (Upper i) A J := by
    dsimp only [targetUpperFamily]
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [hrhs]
  refine fixedSphere_probe q J A (uliftStdIso.{u,u+1} ⦋i+1⦌) _
    (strictEnrichedPostcompose A.val (targetUpperProj p q i)) ?_
  rw [Category.assoc, targetFiberUpper, kanPullbackMapOver, pullback.lift_fst,
    ← Category.assoc, targetFixedComparison, pullback.lift_fst, targetSourceFamily,
    coherentHemisphereTarget, fatTargetUpper, pullback.lift_fst]
  congr 2
  apply jointPost_ext A
  rw [relativeCotensor_uncurry_left,
    ← Category.id_comp (strictEnrichedPostcompose A.val (targetUpperProj p q i)),
    jointPost, Over.comp_left, Category.assoc]
  change (sliceSimplicialMappingHomEquiv A.val (midBoundaryObj q).val _
    (strictEnrichedFamily (strictUpperFamily p q i (targetIdProbe p q A i)) _)).left = _
  rw [strictEnrichedFamily, Equiv.apply_symm_apply]
  rfl

private theorem targetComparison_equator :
    letI := targetFibrationPQ p q
    targetFixedComparison p q A i J ≫ targetFiberEquator (targetChartEdge p q J) i (chartVertex J A) =
      L.map (strictEnrichedPostcompose A.val (targetEquatorProj p q i)) ≫
        targetCylinderFamily p q A i J := by
  let : Fibration (p ≫ q) := targetFibrationPQ p q
  apply jointFiber_ext
  rw [Category.assoc, targetFiberEquator, kanPullbackMapOver, pullback.lift_fst,
    ← Category.assoc, targetFixedComparison, pullback.lift_fst, targetSourceFamily,
    coherentHemisphereTarget, fatTargetEquator, pullback.lift_snd,
    Category.assoc, targetCylinderFamily, pullback.lift_fst,
    jointLift_parameter, liftFamily_parameter]
  congr 2
  have hnat : (strictEnrichedPostcompose A.val (targetEquatorProj p q i) ▷ Equator i) ≫
      (β_ (sliceEnrichedMapping A.val (strictCotensor (p ≫ q) (Equator i)).val) (Equator i)).hom =
      (β_ (sliceEnrichedMapping A.val (universalTarget p q i).val) (Equator i)).hom ≫
        (Equator i ◁ strictEnrichedPostcompose A.val (targetEquatorProj p q i)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, hnat, Category.assoc, ← uncurry_natural_left]
  apply jointPost_ext A
  have hr := relativeCotensor_uncurry_left (p ≫ q) (Equator i) A
    (strictEnrichedPostcompose A.val (targetEquatorProj p q i))
  change (sliceSimplicialMappingHomEquiv A.val (preBoundaryObj p q).val _ _).left =
    (sliceSimplicialMappingHomEquiv A.val (fibrationObject (p ≫ q)).val _ _).left
  rw [hr, ← Category.id_comp (strictEnrichedPostcompose A.val (targetEquatorProj p q i)),
    jointPost, Over.comp_left]
  change (sliceSimplicialMappingHomEquiv A.val (preBoundaryObj p q).val _
    (strictEnrichedFamily (strictEquatorFamily p q i (targetIdProbe p q A i)) _)).left = _
  rw [strictEnrichedFamily, Equiv.apply_symm_apply]
  change familyReorder _ _ _ ≫ _ = familyReorder _ _ _ ≫ _
  congr 1
  apply congrArg uncurry
  rw [Category.assoc, targetEquatorProj_fst]

private theorem targetRestriction_fibration [D.Quasicategory] (a y : D _⦋0⦌) :
    Fibration (constantFatOverFiberRestrict (equatorUpper.{u+1} i) a y) := by
  have := cylinderMappingFiber_kanComplex a y
  have h := constantFatOverFiberIso_restrict (equatorUpper.{u+1} i) a y
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  infer_instance

set_option maxHeartbeats 1600000 in
/-- On the entire mapping space from any strict apex `A : KanSlice Z`, the
coherent target comparison into the fixed-apex fat target fiber is an
isomorphism in `toKanHomotopyCategory`. -/
theorem targetFixedComparison_isIso [D.Quasicategory] (hJ : categoricalEquivalences J) :
    IsIso (toKanHomotopyCategory.map (targetFixedComparison p q A i J)) := by
  let : Fibration (p ≫ q) := targetFibrationPQ p q
  let e := targetChartEdge p q J
  let a := chartVertex J A
  let x := chartVertex J (preBoundaryObj p q)
  let y := chartVertex J (midBoundaryObj q)
  have := jointKan A (strictCotensor q (Upper i))
  have := jointKan A (strictCotensor (p ≫ q) (Equator i))
  have := jointKan A (strictCotensor q (Equator i))
  have := kanComplex_fatOvercategoryFiber (SSet.const y : Upper i ⟶ D) (pointClass a)
  have := kanComplex_fatOvercategoryFiber (cylinderDiagram e (Equator i)) (pointClass a)
  have := kanComplex_fatOvercategoryFiber (SSet.const y : Equator i ⟶ D) (pointClass a)
  have := kanComplex_fatOvercategoryFiber (SSet.const x : Equator i ⟶ D) (pointClass a)
  have : Fibration (targetUpperRestrict q i).left := by
    simpa [targetUpperRestrict] using fibration_relativeCotensorRestrict q (equatorUpper i)
  have := jointPost_fibration A (targetUpperRestrict q i)
  have : Fibration (L.map (strictEnrichedPostcompose A.val (targetUpperRestrict q i))) :=
    fibration_ulift _
  have := targetRestriction_fibration i a y
  have hUp : IsIso (toKanHomotopyCategory.map (targetUpperFamily q A i J)) := by
    have := jointRelabel_iso (uliftStdIso.{u,u+1} ⦋i+1⦌) a y
    have : IsIso (toKanHomotopyCategory.map (strictCotensorProbeFatFamily q (Upper i) A J)) := by
      rw [← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
      exact simplicialGeometricWeakEquivalences_of_homotopyInverse
        (strictCotensorProbeFatFamily_homotopyInverse q (Upper i) A J hJ)
    rw [targetUpperFamily, Functor.map_comp]
    infer_instance
  have hEqY : IsIso (toKanHomotopyCategory.map (targetEquatorYFamily q A i J)) := by
    have := jointRelabel_iso (equatorUniverseIso i) a y
    have : IsIso (toKanHomotopyCategory.map (strictCotensorProbeFatFamily q (Equator i) A J)) := by
      rw [← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
      exact simplicialGeometricWeakEquivalences_of_homotopyInverse
        (strictCotensorProbeFatFamily_homotopyInverse q (Equator i) A J hJ)
    rw [targetEquatorYFamily, Functor.map_comp]
    infer_instance
  have hEqX : IsIso (toKanHomotopyCategory.map (targetEquatorXFamily p q A i J)) := by
    have := jointRelabel_iso (equatorUniverseIso i) a x
    have : IsIso (toKanHomotopyCategory.map
        (strictCotensorProbeFatFamily (p ≫ q) (Equator i) A J)) := by
      rw [← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
      exact simplicialGeometricWeakEquivalences_of_homotopyInverse
        (strictCotensorProbeFatFamily_homotopyInverse (p ≫ q) (Equator i) A J hJ)
    rw [targetEquatorXFamily, Functor.map_comp]
    infer_instance
  have hCyl : IsIso (toKanHomotopyCategory.map (targetCylinderFamily p q A i J)) := by
    have htriv := Chapter5.ArrowLimits.isIso_toKanHomotopyCategory_of_trivialKan _
      (targetCylinderFirst_trivial e i a)
    have h := congrArg toKanHomotopyCategory.map (targetCylinderFamily_first p q A i J)
    rw [Functor.map_comp] at h
    exact IsIso.of_isIso_fac_right h
  exact jointPullback_iso (targetStrict_isPullback p q A i) (targetFiber_isPullback e i a)
    _ _ _ _ (targetCylinderFamily_top p q A i J) (targetUpperFamily_restrict q A i J)
    (targetComparison_upper p q A i J) (targetComparison_equator p q A i J)
    hCyl hUp hEqY

end TargetComparisonEquivalence

end

end HigherToposTheory.RelativeHomotopyBoundary
