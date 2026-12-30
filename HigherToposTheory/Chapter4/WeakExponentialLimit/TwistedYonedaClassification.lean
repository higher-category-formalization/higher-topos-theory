module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndViaUnstraightening
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndViaUnstraightening
public import HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
public import HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter1.EnrichedOrdinalTail
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import LeanFormalizations.Quasicategories.FilteredUniverse
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.WalkingLabel
import all HigherToposTheory.Chapter3.PointedSpacesComparisonIso

/-!
# The two-variable Yoneda classifier of the twisted-arrow projection

The mixed Hom in the right cone is computed by reflecting the part of an
ordinal path below the cone vertex, as in HA Proposition 5.2.1.11.
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.SimplicialThickening CartesianMonoidalCategory Limits
  MonoidalCategory Opposite SSet AugmentedSimplexCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeNerve (rightSpacesPoint)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

private abbrev LiftValues := SSet.uliftFunctor.{u + 1,u}

namespace TwistedYoneda

private abbrev Index (n : ℕ) := ULift.{u} (Fin (n + 1))
private abbrev TwistedIndex (n : ℕ) := Index.{u} (n + n + 1)

private abbrev old {n : ℕ} (i : Index.{u} n) : Index.{u} (n + 1) :=
  ⟨i.down.castSucc⟩

private abbrev tip (n : ℕ) : Index.{u} (n + 1) := ⟨Fin.last (n + 1)⟩

private abbrev source {n : ℕ} (i : Index.{u} n) : TwistedIndex.{u} n :=
  ((inl' ⦋n⦌ ⦋n⦌).toOrderHom.uliftMap) i

private abbrev target {n : ℕ} (i : Index.{u} n) : TwistedIndex.{u} n :=
  (inr' ⦋n⦌ ⦋n⦌).toOrderHom.uliftMap (⟨i.down.rev⟩ : Index.{u} n)

private theorem source_val {n : ℕ} (i : Index.{u} n) : (source i).down.val = i.down.val := by
  exact congrArg Fin.val (inl'_eval ⦋n⦌ ⦋n⦌ i.down)

private theorem target_val {n : ℕ} (i : Index.{u} n) :
    (target i).down.val = n + n + 1 - i.down.val := by
  change ((inr' ⦋n⦌ ⦋n⦌).toOrderHom i.down.rev).val = _
  rw [inr'_eval]
  change n + 1 + i.down.rev.val = _
  rw [Fin.val_rev]
  have := i.down.isLt
  omega

private theorem source_le_target {n : ℕ} (i j : Index.{u} n) : source i ≤ target j := by
  change (source i).down.val ≤ (target j).down.val
  rw [source_val, target_val]
  have := i.down.isLt
  have := j.down.isLt
  omega

private theorem old_le_old {n : ℕ} {i j : Index.{u} n} (h : old i ≤ old j) : i ≤ j := h

private theorem source_monotone (n : ℕ) : Monotone (source.{u} (n := n)) :=
  (inl' ⦋n⦌ ⦋n⦌).toOrderHom.uliftMap.monotone

private theorem target_antitone (n : ℕ) : Antitone (target.{u} (n := n)) := by
  intro i j h
  exact (inr' ⦋n⦌ ⦋n⦌).toOrderHom.monotone (Fin.rev_le_rev.mpr h)

private def oldPart {n : ℕ} {i : Index.{u} n} (p : SimplicialThickening.Path (old i) (tip n)) :
    Set (Index.{u} n) :=
  old ⁻¹' p.I

private def reflectedPath {n : ℕ} {i : Index.{u} n} (p : SimplicialThickening.Path (old i) (tip n)) :
    SimplicialThickening.Path (source i) (target i) where
  I := source '' oldPart p ∪ target '' oldPart p
  left := Or.inl (Set.mem_image_of_mem source p.left)
  right := Or.inr (Set.mem_image_of_mem target p.left)
  left_le k hk := by
    rcases hk with ⟨j, hj, rfl⟩ | ⟨j, _, rfl⟩
    · exact source_monotone n (old_le_old (p.left_le _ hj))
    · exact source_le_target i j
  le_right k hk := by
    rcases hk with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
    · exact source_le_target j i
    · exact target_antitone n (old_le_old (p.left_le _ hj))

private def reflectedPaths {n : ℕ} (i : Index.{u} n) :
    SimplicialThickening.Path (old i) (tip n) ⥤ SimplicialThickening.Path (source i) (target i) where
  obj := reflectedPath
  map f := InducedCategory.homMk (homOfLE
    (Set.union_subset_union (Set.image_mono (Set.preimage_mono f.hom.le))
      (Set.image_mono (Set.preimage_mono f.hom.le))))

private theorem old_injective (n : ℕ) : Function.Injective (old.{u} (n := n)) := by
  intro i j h
  exact ULift.ext (Fin.castSucc_injective _ (congrArg ULift.down h))

private theorem old_ne_tip {n : ℕ} (i : Index.{u} n) : old i ≠ tip n := by
  intro h
  have hv := congrArg (fun j : Index (n + 1) ↦ j.down.val) h
  change i.down.val = n + 1 at hv
  have := i.down.isLt
  omega

private theorem old_or_tip {n : ℕ} (i : Index.{u} (n + 1)) :
    (∃ j, i = old j) ∨ i = tip n := by
  obtain ⟨i⟩ := i
  induction i using Fin.lastCases with
  | last => exact Or.inr rfl
  | cast j => exact Or.inl ⟨⟨j⟩, rfl⟩

private abbrev oldOrderHom (n : ℕ) : Index.{u} n →o Index.{u} (n + 1) :=
  ⟨old, fun _ _ h ↦ h⟩

private theorem reflectedPath_comp_I {n : ℕ} {i j : Index.{u} n}
    (p : SimplicialThickening.Path i j) (q : SimplicialThickening.Path (old j) (tip n)) :
    (reflectedPath (i := i)
      ((SimplicialThickening.functorMap (oldOrderHom n) ⟨i⟩ ⟨j⟩).obj p ≫ q)).I =
      source '' p.I ∪ (reflectedPath q).I ∪ target '' p.I := by
  change source '' (old ⁻¹' (old '' p.I ∪ q.I)) ∪ target '' (old ⁻¹' (old '' p.I ∪ q.I)) = _
  rw [Set.preimage_union, Set.preimage_image_eq _ (old_injective n), Set.image_union, Set.image_union]
  change (source '' p.I ∪ source '' oldPart q) ∪ (target '' p.I ∪ target '' oldPart q) =
    source '' p.I ∪ (source '' oldPart q ∪ target '' oldPart q) ∪ target '' p.I
  ext k
  simp only [Set.mem_union]
  tauto

private abbrev indexMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    Index.{u} m →o Index.{u} n := f.toOrderHom.uliftMap

private abbrev coneIndexMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    Index.{u} (m + 1) →o Index.{u} (n + 1) := indexMap (enrichedOrdinalTailMap f)

private abbrev twistedIndexMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    TwistedIndex.{u} m →o TwistedIndex.{u} n := (twistedArrowOrdinal.map f).toOrderHom.uliftMap

private theorem coneIndexMap_old {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Index.{u} m) :
    coneIndexMap f (old i) = old (indexMap f i) :=
  ULift.ext (enrichedOrdinalTailMap_castSucc f i.down)

private theorem coneIndexMap_tip {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    coneIndexMap.{u} f (tip m) = tip n :=
  ULift.ext (enrichedOrdinalTailMap_last f)

private theorem twistedIndexMap_source {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Index.{u} m) :
    twistedIndexMap f (source i) = source (indexMap f i) := by
  have h := congrArg WithInitial.down (inl_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map f) (AugmentedSimplexCategory.inclusion.map (SimplexCategory.rev.map f)))
  change inl' ⦋m⦌ ⦋m⦌ ≫ twistedArrowOrdinal.map f =
    f ≫ inl' ⦋n⦌ ⦋n⦌ at h
  exact ULift.ext (congrArg (fun g ↦ SimplexCategory.Hom.toOrderHom g i.down) h)

private theorem twistedIndexMap_target {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Index.{u} m) :
    twistedIndexMap f (target i) = target (indexMap f i) := by
  have h := congrArg WithInitial.down (inr_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map f) (AugmentedSimplexCategory.inclusion.map (SimplexCategory.rev.map f)))
  change inr' ⦋m⦌ ⦋m⦌ ≫ twistedArrowOrdinal.map f =
    SimplexCategory.rev.map f ≫ inr' ⦋n⦌ ⦋n⦌ at h
  have hi := congrArg (fun g ↦ SimplexCategory.Hom.toOrderHom g i.down.rev) h
  apply ULift.ext
  refine hi.trans ?_
  apply congrArg (inr' ⦋n⦌ ⦋n⦌).toOrderHom
  change (f.toOrderHom i.down.rev.rev).rev = (f.toOrderHom i.down).rev
  rw [Fin.rev_rev]

private theorem oldPart_image {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (S : Set (Index.{u} (m + 1))) :
    old ⁻¹' (coneIndexMap f '' S) = indexMap f '' (old ⁻¹' S) := by
  ext j
  constructor
  · rintro ⟨k, hk, e⟩
    rcases old_or_tip k with ⟨i, rfl⟩ | rfl
    · exact ⟨i, hk, old_injective n ((coneIndexMap_old f i).symm.trans e)⟩
    · rw [coneIndexMap_tip] at e
      exact (old_ne_tip j e.symm).elim
  · rintro ⟨i, hi, rfl⟩
    exact ⟨old i, hi, coneIndexMap_old f i⟩

private theorem reflectedPath_naturality_I {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) {i : Index.{u} m}
    (p : SimplicialThickening.Path (old i) (tip m))
    (q : SimplicialThickening.Path (old (indexMap f i)) (tip n))
    (hq : q.I = coneIndexMap f '' p.I) :
    (reflectedPath q).I = twistedIndexMap f '' (reflectedPath p).I := by
  change source '' (old ⁻¹' q.I) ∪ target '' (old ⁻¹' q.I) =
    twistedIndexMap f '' (source '' oldPart p ∪ target '' oldPart p)
  rw [hq, oldPart_image, Set.image_union]
  simp only [Set.image_image, twistedIndexMap_source, twistedIndexMap_target, oldPart]

open SimplicialPresheaf.Correspondence (asSCat apex reverseHomIsInitial)
open NativeCoherentOpposite (revForward opHom opOpHom)

private abbrev EnrichedOp := NativeCoherentOpposite.O
open SimplicialCategoryProduct (pair π₁ π₂ pair_π₁ pair_π₂)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)

private abbrev ordinal (n : ℕ) := cosimplicialThickening.{u}.obj ⦋n⦌
private abbrev coneTip (n : ℕ) : ordinal.{u} (n + 1) := ⟨tip n⟩

private abbrev coneFace (n : ℕ) : ordinal.{u} n ⟶ ordinal.{u} (n + 1) :=
  SimplicialThickening.functor (oldOrderHom n)

private abbrev conePresheaf (n : ℕ) := enrichedHomPresheaf (coneFace.{u} n) (coneTip n)

private abbrev coneEvaluation (n : ℕ) :
    asSCat (conePresheaf.{u} n) ⟶ ordinal.{u} (n + 1) :=
  enrichedHomPresheafEvaluation (coneFace n) (coneTip n)

private theorem coneEvaluation_bijective (n : ℕ) : Function.Bijective (coneEvaluation.{u} n).obj := by
  constructor
  · intro a b h
    cases a <;> cases b
    · rfl
    · exact (old_ne_tip _ (congrArg SimplicialThickening.as h.symm)).elim
    · exact (old_ne_tip _ (congrArg SimplicialThickening.as h)).elim
    · congr 1
      exact SimplicialThickening.mk.injEq .. |>.mpr
        (old_injective n (congrArg SimplicialThickening.as h))
  · rintro ⟨i⟩
    rcases old_or_tip i with ⟨j, rfl⟩ | rfl
    · exact ⟨some ⟨j⟩, rfl⟩
    · exact ⟨none, rfl⟩

private theorem coneFace_fullyFaithful (n : ℕ) (a b : ordinal.{u} n) :
    IsIso ((coneFace n).map a b) := by
  let F : SimplicialThickening.Path a.as b.as ⥤
      SimplicialThickening.Path (old a.as) (old b.as) :=
    SimplicialThickening.functorMap (oldOrderHom n) a b
  let G : SimplicialThickening.Path (old a.as) (old b.as) ⥤
      SimplicialThickening.Path a.as b.as :=
    { obj := fun p ↦
        { I := old ⁻¹' p.I
          left := p.left
          right := p.right
          left_le := fun k hk ↦ old_le_old (p.left_le _ hk)
          le_right := fun k hk ↦ old_le_old (p.le_right _ hk) }
      map := fun f ↦ InducedCategory.homMk (homOfLE (Set.preimage_mono f.hom.le)) }
  change IsIso (nerveMap F)
  refine ⟨nerveMap G, ?_, ?_⟩
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin (C := SimplicialThickening.Path a.as b.as)
    funext k
    apply SimplicialThickening.Path.ext
    exact Set.preimage_image_eq _ (old_injective n)
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin (C := SimplicialThickening.Path (old a.as) (old b.as))
    funext k
    apply SimplicialThickening.Path.ext
    change old '' (old ⁻¹' (p.obj k).I) = (p.obj k).I
    apply Set.image_preimage_eq_of_subset
    intro i hi
    rcases old_or_tip i with ⟨j, rfl⟩ | rfl
    · exact ⟨j, rfl⟩
    have hb := (p.obj k).le_right _ hi
    change n + 1 ≤ b.as.down.val at hb
    exact ((Nat.not_le_of_lt (show b.as.down.val < n + 1 from b.as.down.isLt)) hb).elim

private theorem coneEvaluation_fullyFaithful (n : ℕ) :
    EnrichedEquivalence.FullyFaithful (coneEvaluation.{u} n) := by
  intro a b
  cases a <;> cases b
  · exact SimplicialThickening.isIso_eId (coneTip n)
  · rename_i b
    apply isIso_of_isInitial (reverseHomIsInitial (conePresheaf n) b)
    apply simplicialThickening_isInitial_of_lt
    exact Fin.castSucc_lt_last b.as.down
  · change IsIso (𝟙 _)
    infer_instance
  · exact coneFace_fullyFaithful n _ _

private def coneObjectEquiv (n : ℕ) : asSCat (conePresheaf.{u} n) ≃ ordinal.{u} (n + 1) :=
  Equiv.ofBijective (coneEvaluation n).obj (coneEvaluation_bijective n)

private def coneEvaluationIso (n : ℕ) : asSCat (conePresheaf.{u} n) ≅ ordinal.{u} (n + 1) := by
  let f := coneEvaluation.{u} n
  let e := coneObjectEquiv.{u} n
  let h := coneEvaluation_fullyFaithful.{u} n
  let g := strictEnrichedSection f e (fun _ ↦ rfl) h
  have hgf := strictEnrichedSection_comp f e (fun _ ↦ rfl) h
  let : Mono f := mono_of_enrichedFullyFaithful_obj_injective f h e.injective
  refine ⟨f, g, (cancel_mono f).mp ?_, hgf⟩
  rw [Category.assoc, hgf, Category.comp_id, Category.id_comp]

private abbrev product (D : SmallSimplicialCategory.{u}) := SimplicialCategoryProduct.obj D (EnrichedOp D)

private abbrev turnProduct (D : SmallSimplicialCategory.{u}) :
    EnrichedOp (product D) ⟶ SimplicialCategoryProduct.obj (EnrichedOp D) D :=
  pair (opHom (π₁ D (EnrichedOp D))) (opHom (π₂ D (EnrichedOp D)) ≫ opOpHom D)

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

set_option backward.isDefEq.respectTransparency false in
private def forgetKan : EnrichedFunctor SSet.{u} KanCat.{u} SSet.{u} where
  obj K := K.obj
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp X Y Z := by
    let A := X ⟶[SSet.{u}] Y
    let B := Y ⟶[SSet.{u}] Z
    have h : (𝟙 A ⊗ₘ 𝟙 B) = 𝟙 (A ⊗ B) := by simp
    exact (Category.comp_id _).trans ((RelativeNerve.kanComposition X Y Z).trans
      (((congrArg (fun t ↦ t ≫ eComp SSet.{u} X.obj Y.obj Z.obj) h).trans
        (Category.id_comp _)).symm))

private abbrev homPresheaf (D : SmallSimplicialCategory.{u})
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) : SimplicialPresheaf (product D) :=
  ((turnProduct D).comp SSet.{u} (coherentTwoVariableHom D hD)).comp SSet.{u} forgetKan

private abbrev sourceFace (n : ℕ) : ordinal.{u} n ⟶ ordinal.{u} (n + n + 1) :=
  cosimplicialThickening.map (inl' ⦋n⦌ ⦋n⦌)

private abbrev targetFace (n : ℕ) : ordinal.{u} n ⟶ EnrichedOp (ordinal.{u} (n + n + 1)) :=
  revForward ⦋n⦌ ≫ opHom (cosimplicialThickening.map (inr' ⦋n⦌ ⦋n⦌))

private abbrev projectedBlocks {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (F : ordinal.{u} (n + n + 1) ⟶ D) : ordinal.{u} n ⟶ product D :=
  pair (sourceFace n ≫ F) (targetFace n ≫ opHom F)

private abbrev mixedMap {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) (i : ordinal.{u} n) :
    (conePresheaf n).value i ⟶ (homPresheaf D hD).value ((projectedBlocks F).obj i) :=
  (nerveMap (reflectedPaths i.as) :
    nerve (SimplicialThickening.Path (old i.as) (tip n)) ⟶ _) ≫
      F.map ⟨source i.as⟩ ⟨target i.as⟩

set_option backward.isDefEq.respectTransparency false in
private theorem homPresheaf_action_app {D : SmallSimplicialCategory.{u}}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (x y : product D) (d : SimplexCategoryᵒᵖ)
    (f : (x ⟶[SSet.{u}] y).obj d) (h : ((homPresheaf D hD).value y).obj d) :
    ((homPresheaf D hD).action x y).app d (f, h) =
      (eComp SSet.{u} x.1 y.1 x.2.unop).app d
        (f.1, (eComp SSet.{u} y.1 y.2.unop x.2.unop).app d (h, f.2)) := by
  change (MonoidalClosed.uncurry (((turnProduct D).map (op y) (op x) ≫
      MonoidalClosed.curry (homAction (B := D) ((turnProduct D).obj (op y))
        ((turnProduct D).obj (op x)))) ≫ 𝟙 _)).app d (h, f) = _
  rw [Category.comp_id, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  rfl

private abbrev targetPaths {n : ℕ} (i j : ordinal.{u} n) :
    SimplicialThickening.Path i.as j.as ⥤
      SimplicialThickening.Path (target j.as) (target i.as) :=
  NativeCoherentOpposite.revPaths i.as j.as ⋙
    SimplicialThickening.functorMap (inr' ⦋n⦌ ⦋n⦌).toOrderHom.uliftMap
      ⟨NativeCoherentOpposite.rev j.as⟩ ⟨NativeCoherentOpposite.rev i.as⟩

private theorem targetPaths_obj_I {n : ℕ} {i j : ordinal.{u} n}
    (p : SimplicialThickening.Path i.as j.as) :
    ((targetPaths i j).obj p).I = target '' p.I := by
  change _ '' (NativeCoherentOpposite.rev '' p.I) = _
  rw [Set.image_image]

private theorem reflectedPaths_comp {n : ℕ} (i j : ordinal.{u} n) (d : SimplexCategoryᵒᵖ)
    (p : (nerve (SimplicialThickening.Path i.as j.as)).obj d)
    (q : (nerve (SimplicialThickening.Path (old j.as) (tip n))).obj d) :
    (nerveMap (reflectedPaths i.as)).app d
      ((eComp SSet.{u} ((coneFace n).obj i) ((coneFace n).obj j) (coneTip n)).app d
        (((coneFace n).map i j).app d p, q)) =
    (eComp SSet.{u} (⟨source i.as⟩ : ordinal.{u} (n + n + 1)) ⟨source j.as⟩ ⟨target i.as⟩).app d
      (((sourceFace n).map i j).app d p,
        (eComp SSet.{u} (⟨source j.as⟩ : ordinal.{u} (n + n + 1)) ⟨target j.as⟩ ⟨target i.as⟩).app d
          ((nerveMap (reflectedPaths j.as)).app d q, (nerveMap (targetPaths i j)).app d p)) := by
  apply nerve.ext_of_isThin (C := SimplicialThickening.Path (source i.as) (target i.as))
  funext k
  apply SimplicialThickening.Path.ext
  let F : SimplicialThickening.Path i.as j.as ⥤
      SimplicialThickening.Path (old i.as) (old j.as) :=
    SimplicialThickening.functorMap (oldOrderHom n) i j
  let a : SimplicialThickening (Index.{u} (n + 1)) := ⟨old i.as⟩
  let b : SimplicialThickening (Index.{u} (n + 1)) := ⟨old j.as⟩
  let c : SimplicialThickening (Index.{u} (n + 1)) := ⟨tip n⟩
  let concat (f : a ⟶ b) (g : b ⟶ c) : a ⟶ c := f ≫ g
  change (reflectedPath (i := i.as) (concat (F.obj (p.obj k)) (q.obj k))).I =
    source '' (p.obj k).I ∪ ((reflectedPath (q.obj k)).I ∪ ((targetPaths i j).obj (p.obj k)).I)
  dsimp only [concat, F, a, b, c]
  rw [reflectedPath_comp_I, targetPaths_obj_I, Set.union_assoc]

private theorem map_eComp_app {A D : SmallSimplicialCategory.{u}} (F : A ⟶ D)
    (i j k : A) (d : SimplexCategoryᵒᵖ)
    (p : (i ⟶[SSet.{u}] j).obj d) (q : (j ⟶[SSet.{u}] k).obj d) :
    (F.map i k).app d ((eComp SSet.{u} i j k).app d (p, q)) =
      (eComp SSet.{u} (F.obj i) (F.obj j) (F.obj k)).app d
        ((F.map i j).app d p, (F.map j k).app d q) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp i j k) d)
    (⟨p, q⟩ : ((i ⟶[SSet.{u}] j) ⊗ (j ⟶[SSet.{u}] k)).obj d)

set_option backward.isDefEq.respectTransparency false in
private theorem mixedMap_action {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) (i j : ordinal.{u} n) :
    (conePresheaf n).action i j ≫ mixedMap hD F i =
      ((projectedBlocks F).map i j ⊗ₘ mixedMap hD F j) ≫
        (homPresheaf D hD).action ((projectedBlocks F).obj i) ((projectedBlocks F).obj j) := by
  rw [enrichedHomPresheaf_action]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨p, q⟩
  let t := n + n + 1
  let a : ordinal.{u} t := ⟨source i.as⟩
  let b : ordinal.{u} t := ⟨source j.as⟩
  let c : ordinal.{u} t := ⟨target j.as⟩
  let e : ordinal.{u} t := ⟨target i.as⟩
  change (F.map a e).app d ((nerveMap (reflectedPaths i.as)).app d
      ((eComp SSet.{u} ((coneFace n).obj i) ((coneFace n).obj j) (coneTip n)).app d
        (((coneFace n).map i j).app d p, q))) =
    ((homPresheaf D hD).action ((projectedBlocks F).obj i) ((projectedBlocks F).obj j)).app d
      (((projectedBlocks F).map i j).app d p, (mixedMap hD F j).app d q)
  rw [reflectedPaths_comp, homPresheaf_action_app]
  rw [map_eComp_app, map_eComp_app]
  rfl

private def simplexInCollage {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) :
    ordinal.{u} (n + 1) ⟶ asSCat (homPresheaf D hD) :=
  (coneEvaluationIso n).inv ≫ correspondenceMapAlong (projectedBlocks F)
    (mixedMap hD F) (mixedMap_action hD F)

private theorem inl_tensor {a b c d : SimplexCategory} (f : a ⟶ b) (g : c ⟶ d) :
    inl' a c ≫ tensorHomOf f g = f ≫ inl' b d :=
  inl_comp_tensorHom (x₁ := .of a) (y₁ := .of b) (x₂ := .of c) (y₂ := .of d) f g

private theorem inr_tensor {a b c d : SimplexCategory} (f : a ⟶ b) (g : c ⟶ d) :
    inr' a c ≫ tensorHomOf f g = g ≫ inr' b d :=
  inr_comp_tensorHom (x₁ := .of a) (y₁ := .of b) (x₂ := .of c) (y₂ := .of d) f g

private abbrev ordinalMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : ordinal.{u} m ⟶ ordinal.{u} n :=
  cosimplicialThickening.map f

private abbrev coneMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) := ordinalMap.{u} (enrichedOrdinalTailMap f)

private abbrev twistedMapOrdinal {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :=
  cosimplicialThickening.{u}.map (twistedArrowOrdinal.map f)

private theorem coneFace_naturality {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    coneFace.{u} m ≫ coneMap f = ordinalMap f ≫ coneFace n := by
  change cosimplicialThickening.{u}.map (inl' ⦋m⦌ ⦋0⦌) ≫ _ =
    _ ≫ cosimplicialThickening.{u}.map (inl' ⦋n⦌ ⦋0⦌)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg cosimplicialThickening.map (inl_tensor f (𝟙 ⦋0⦌))

private theorem sourceFace_naturality {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    sourceFace.{u} m ≫ twistedMapOrdinal f = ordinalMap f ≫ sourceFace n := by
  change cosimplicialThickening.{u}.map (inl' ⦋m⦌ ⦋m⦌) ≫ _ =
    _ ≫ cosimplicialThickening.{u}.map (inl' ⦋n⦌ ⦋n⦌)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg cosimplicialThickening.map (inl_tensor f (SimplexCategory.rev.map f))

set_option backward.isDefEq.respectTransparency false in
private theorem targetFace_naturality {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    targetFace.{u} m ≫ opHom (twistedMapOrdinal f) = ordinalMap f ≫ targetFace n := by
  have h := NativeCoherentOpposite.stdOpposite_natural.{u} (SimplexCategory.rev.map f)
  rw [SimplexCategory.rev_map_rev_map] at h
  change ordinalMap f ≫ revForward ⦋n⦌ =
    revForward ⦋m⦌ ≫ NativeCoherentOpposite.enrichedOp.map (ordinalMap (SimplexCategory.rev.map f)) at h
  change (revForward ⦋m⦌ ≫ NativeCoherentOpposite.enrichedOp.map _) ≫
      NativeCoherentOpposite.enrichedOp.map _ =
    ordinalMap f ≫ revForward ⦋n⦌ ≫ NativeCoherentOpposite.enrichedOp.map _
  simp only [← Category.assoc]
  rw [h]
  simp only [Category.assoc, ← Functor.map_comp]
  exact congrArg (fun g ↦ revForward ⦋m⦌ ≫ NativeCoherentOpposite.enrichedOp.map
    (cosimplicialThickening.map g)) (inr_tensor f (SimplexCategory.rev.map f))

set_option backward.isDefEq.respectTransparency false in
private theorem projectedBlocks_naturality {D : SmallSimplicialCategory.{u}} {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (F : ordinal.{u} (n + n + 1) ⟶ D) :
    projectedBlocks (twistedMapOrdinal f ≫ F) = ordinalMap f ≫ projectedBlocks F := by
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit D (EnrichedOp D))
  · change projectedBlocks (twistedMapOrdinal f ≫ F) ≫ π₁ D (EnrichedOp D) =
      (ordinalMap f ≫ projectedBlocks F) ≫ π₁ D (EnrichedOp D)
    simp only [projectedBlocks, Category.assoc, pair_π₁]
    rw [← Category.assoc (sourceFace m), sourceFace_naturality, Category.assoc]
  · change projectedBlocks (twistedMapOrdinal f ≫ F) ≫ π₂ D (EnrichedOp D) =
      (ordinalMap f ≫ projectedBlocks F) ≫ π₂ D (EnrichedOp D)
    simp only [projectedBlocks, Category.assoc, pair_π₂]
    change targetFace m ≫ NativeCoherentOpposite.enrichedOp.map (twistedMapOrdinal f ≫ F) = _
    rw [Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun g ↦ g ≫ opHom F) (targetFace_naturality f)).trans
        (Category.assoc _ _ _))

private theorem coneMap_tip {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (coneMap.{u} f).obj (coneTip m) = coneTip n :=
  congrArg SimplicialThickening.mk (coneIndexMap_tip f)

private abbrev coneCorrespondenceMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    asSCat (conePresheaf.{u} m) ⟶ asSCat (conePresheaf.{u} n) :=
  homPresheafCorrespondenceMap (ordinalMap f) (coneFace m) (coneFace n)
    (coneMap f) (coneFace_naturality f) (coneTip m) (coneTip n) (coneMap_tip f)

private abbrev sourceObj {n : ℕ} (i : ordinal.{u} n) :
    ordinal.{u} (n + n + 1) := ⟨source i.as⟩

private abbrev targetObj {n : ℕ} (i : ordinal.{u} n) :
    ordinal.{u} (n + n + 1) := ⟨target i.as⟩

private abbrev reflectedMap {n : ℕ} (i : ordinal.{u} n) :
    (conePresheaf n).value i ⟶ (sourceObj i ⟶[SSet.{u}] targetObj i) :=
  (nerveMap (reflectedPaths i.as) : nerve (SimplicialThickening.Path (old i.as) (tip n)) ⟶ _)

private abbrev reflectedConeComponent {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : ordinal.{u} m) :=
  homPresheafComparisonComponent (ordinalMap f) (coneFace m) (coneFace n)
    (coneMap f) (coneFace_naturality f) (coneTip m) (coneTip n) (coneMap_tip f) i

private abbrev collapseTarget (n : ℕ) : TwistedIndex.{u} n →o Index.{u} (n + 1) :=
  (collapseTwistedOrdinal.app ⦋n⦌).toOrderHom.uliftMap

private theorem collapseTarget_source {n : ℕ} (i : Index.{u} n) :
    collapseTarget n (source i) = old i := by
  have h := inl_tensor (𝟙 ⦋n⦌) (collapseToPoint ⦋n⦌)
  rw [Category.id_comp] at h
  exact ULift.ext (congrArg (fun g ↦ SimplexCategory.Hom.toOrderHom g i.down) h)

private theorem collapseTarget_target {n : ℕ} (i : Index.{u} n) :
    collapseTarget n (target i) = tip n := by
  have h := inr_tensor (𝟙 ⦋n⦌) (collapseToPoint ⦋n⦌)
  exact ULift.ext (congrArg (fun g ↦ SimplexCategory.Hom.toOrderHom g i.down.rev) h)

private theorem collapseTarget_reflectedPath {n : ℕ} {i : Index.{u} n}
    (p : SimplicialThickening.Path (old i) (tip n)) :
    collapseTarget n '' (reflectedPath p).I = p.I := by
  change collapseTarget n '' (source '' oldPart p ∪ target '' oldPart p) = _
  rw [Set.image_union, Set.image_image, Set.image_image]
  simp only [collapseTarget_source, collapseTarget_target]
  ext j
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨_, _, rfl⟩)
    · exact hk
    · exact p.right
  · intro hj
    rcases old_or_tip j with ⟨k, rfl⟩ | rfl
    · exact Or.inl ⟨k, hj, rfl⟩
    · exact Or.inr ⟨i, p.left, rfl⟩

private abbrev collapseTargetFunctor (n : ℕ) :=
  cosimplicialThickening.{u}.map (collapseTwistedOrdinal.app ⦋n⦌)

private theorem sourceFace_collapse (n : ℕ) :
    sourceFace.{u} n ≫ collapseTargetFunctor n = coneFace n := by
  change cosimplicialThickening.{u}.map (inl' ⦋n⦌ ⦋n⦌) ≫
    cosimplicialThickening.map (tensorHomOf (𝟙 ⦋n⦌) (collapseToPoint ⦋n⦌)) =
      cosimplicialThickening.map (inl' ⦋n⦌ ⦋0⦌)
  rw [← Functor.map_comp, inl_tensor, Category.id_comp]

private theorem targetFace_collapse_obj {n : ℕ} (i : ordinal.{u} n) :
    (targetFace n ≫ opHom (collapseTargetFunctor n)).obj i = op (coneTip n) :=
  congrArg (Opposite.op ∘ SimplicialThickening.mk) (collapseTarget_target i.as)

private theorem reflectedMap_collapse {n : ℕ} (i : ordinal.{u} n) :
    reflectedMap i ≫ homMap (collapseTargetFunctor n)
      (congrArg SimplicialThickening.mk (collapseTarget_source i.as))
      (congrArg SimplicialThickening.mk (collapseTarget_target i.as)) = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro p
  apply nerve.ext_of_isThin (C := SimplicialThickening.Path (old i.as) (tip n))
  funext k
  apply SimplicialThickening.Path.ext
  let P : (nerve (SimplicialThickening.Path (old i.as) (tip n))).obj d := p
  let R : (nerve (SimplicialThickening.Path
      (collapseTarget n (source i.as)) (collapseTarget n (target i.as)))).obj d :=
    ((collapseTargetFunctor n).map (sourceObj i) (targetObj i)).app d ((reflectedMap i).app d p)
  change (((eqToHom (by rw [collapseTarget_source, collapseTarget_target]) :
    nerve (SimplicialThickening.Path (collapseTarget n (source i.as))
      (collapseTarget n (target i.as))) ⟶ nerve (SimplicialThickening.Path (old i.as) (tip n))).app d R).obj k).I =
      (P.obj k).I
  rw [NativeCoherentOpposite.pathCast_I (collapseTarget_source i.as) (collapseTarget_target i.as)]
  exact collapseTarget_reflectedPath (P.obj k)

private theorem mixedValue_collapse {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (G : ordinal.{u} (n + 1) ⟶ D) (i : ordinal.{u} n) :
    (homPresheaf D hD).value ((projectedBlocks (collapseTargetFunctor n ≫ G)).obj i) =
      (G.obj ((coneFace n).obj i) ⟶[SSet.{u}] G.obj (coneTip n)) := by
  change (G.obj ⟨collapseTarget n (source i.as)⟩ ⟶[SSet.{u}]
    G.obj ⟨collapseTarget n (target i.as)⟩) = _
  rw [collapseTarget_source, collapseTarget_target]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem mixedMap_collapse {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (G : ordinal.{u} (n + 1) ⟶ D) (i : ordinal.{u} n) :
    mixedMap hD (collapseTargetFunctor n ≫ G) i ≫
      eqToHom (mixedValue_collapse hD G i) =
      G.map ((coneFace n).obj i) (coneTip n) := by
  let a : (collapseTargetFunctor n).obj (sourceObj i) = (coneFace n).obj i :=
    congrArg SimplicialThickening.mk (collapseTarget_source i.as)
  let b : (collapseTargetFunctor n).obj (targetObj i) = coneTip n :=
    congrArg SimplicialThickening.mk (collapseTarget_target i.as)
  have h := LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp
    (F := collapseTargetFunctor n) (G := G) (H := collapseTargetFunctor n ≫ G)
    rfl a b rfl rfl (congrArg G.obj a) (congrArg G.obj b)
  change (reflectedMap i ≫ (collapseTargetFunctor n ≫ G).map (sourceObj i) (targetObj i)) ≫
    eqToHom _ = _
  rw [Category.assoc]
  change reflectedMap i ≫
    homMap (collapseTargetFunctor n ≫ G) (congrArg G.obj a) (congrArg G.obj b) = _
  rw [← h, ← Category.assoc, reflectedMap_collapse, Category.id_comp]
  exact Category.comp_id _

private theorem reflectedMap_naturality {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : ordinal.{u} m) :
    reflectedConeComponent f i ≫ reflectedMap ((ordinalMap f).obj i) =
      reflectedMap i ≫ homMap (twistedMapOrdinal f)
        (congrArg SimplicialThickening.mk (twistedIndexMap_source f i.as))
        (congrArg SimplicialThickening.mk (twistedIndexMap_target f i.as)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro p
  apply nerve.ext_of_isThin (C := SimplicialThickening.Path
    (source (indexMap f i.as)) (target (indexMap f i.as)))
  funext k
  apply SimplicialThickening.Path.ext
  let a := old i.as
  let b := tip m
  let c := old (indexMap f i.as)
  let e := tip n
  let P : (nerve (SimplicialThickening.Path a b)).obj d := p
  let Q : (nerve (SimplicialThickening.Path (coneIndexMap f a) (coneIndexMap f b))).obj d :=
    ((coneMap f).map ⟨a⟩ ⟨b⟩).app d P
  let q : (nerve (SimplicialThickening.Path c e)).obj d :=
    (eqToHom (by rw [coneIndexMap_old, coneIndexMap_tip]) :
      nerve (SimplicialThickening.Path (coneIndexMap f a) (coneIndexMap f b)) ⟶ _).app d Q
  let R : (nerve (SimplicialThickening.Path (twistedIndexMap f (source i.as))
      (twistedIndexMap f (target i.as)))).obj d :=
    ((twistedMapOrdinal f).map (sourceObj i) (targetObj i)).app d ((reflectedMap i).app d p)
  change (reflectedPath (q.obj k)).I =
    ((eqToHom (by rw [twistedIndexMap_source, twistedIndexMap_target]) :
      nerve (SimplicialThickening.Path (twistedIndexMap f (source i.as))
        (twistedIndexMap f (target i.as))) ⟶
      nerve (SimplicialThickening.Path (source (indexMap f i.as))
        (target (indexMap f i.as)))).app d R |>.obj k).I
  rw [NativeCoherentOpposite.pathCast_I (twistedIndexMap_source f i.as) (twistedIndexMap_target f i.as)]
  have hq : (q.obj k).I = coneIndexMap f '' (P.obj k).I := by
    exact NativeCoherentOpposite.pathCast_I (coneIndexMap_old f i.as) (coneIndexMap_tip f) Q k
  exact reflectedPath_naturality_I f (P.obj k) (q.obj k) hq

private theorem projectedBlocks_obj_naturality {D : SmallSimplicialCategory.{u}} {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (F : ordinal.{u} (n + n + 1) ⟶ D) (i : ordinal.{u} m) :
    (projectedBlocks (twistedMapOrdinal f ≫ F)).obj i =
      (projectedBlocks F).obj ((ordinalMap f).obj i) :=
  congrArg (fun G : ordinal.{u} m ⟶ product D ↦ G.obj i) (projectedBlocks_naturality f F)

set_option backward.isDefEq.respectTransparency false in
private theorem mixedMap_naturality {D : SmallSimplicialCategory.{u}} {m n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (F : ordinal.{u} (n + n + 1) ⟶ D) (i : ordinal.{u} m) :
    mixedMap hD (twistedMapOrdinal f ≫ F) i ≫
      eqToHom (congrArg (homPresheaf D hD).value (projectedBlocks_obj_naturality f F i)) =
    reflectedConeComponent f i ≫ mixedMap hD F ((ordinalMap f).obj i) := by
  let a : (twistedMapOrdinal f).obj (sourceObj i) = sourceObj ((ordinalMap f).obj i) :=
    congrArg SimplicialThickening.mk (twistedIndexMap_source f i.as)
  let b : (twistedMapOrdinal f).obj (targetObj i) = targetObj ((ordinalMap f).obj i) :=
    congrArg SimplicialThickening.mk (twistedIndexMap_target f i.as)
  change (reflectedMap i ≫ homMap (twistedMapOrdinal f ≫ F) rfl rfl) ≫ eqToHom _ =
    reflectedConeComponent f i ≫ reflectedMap ((ordinalMap f).obj i) ≫ homMap F rfl rfl
  rw [Category.assoc, ← Category.assoc (reflectedConeComponent f i), reflectedMap_naturality,
    Category.assoc]
  apply congrArg (fun t ↦ reflectedMap i ≫ t)
  change _ = homMap (twistedMapOrdinal f) a b ≫ homMap F rfl rfl
  rw [LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp
    (H := twistedMapOrdinal f ≫ F) rfl a b rfl rfl (congrArg F.obj a) (congrArg F.obj b)]
  simp only [homMap, eqToHom_refl, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem coneCorrespondence_naturality {D : SmallSimplicialCategory.{u}} {m n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (F : ordinal.{u} (n + n + 1) ⟶ D) :
    correspondenceMapAlong (projectedBlocks (twistedMapOrdinal f ≫ F)) _ (mixedMap_action hD _) =
      coneCorrespondenceMap f ≫
        correspondenceMapAlong (projectedBlocks F) _ (mixedMap_action hD _) := by
  let A := correspondenceMapAlong (projectedBlocks (twistedMapOrdinal f ≫ F)) _ (mixedMap_action hD _)
  let B := coneCorrespondenceMap f ≫
    correspondenceMapAlong (projectedBlocks F) _ (mixedMap_action hD _)
  let h (x : asSCat (conePresheaf.{u} m)) : A.obj x = B.obj x := match x with
    | .some i => congrArg some (projectedBlocks_obj_naturality f F i)
    | .none => rfl
  refine EnrichedFunctor.ext SSet.{u} h ?_
  intro x y
  cases x <;> cases y
  case none.none =>
    change (𝟙 (𝟙_ SSet.{u})) ≫ eqToHom _ = 𝟙 _ ≫ 𝟙 _
    simp
  case none.some y => exact (reverseHomIsInitial (conePresheaf m) y).hom_ext _ _
  case some.none x =>
    exact mixedMap_naturality hD f F x
  case some.some x y =>
    let h₁ := projectedBlocks_obj_naturality f F x
    let h₂ := projectedBlocks_obj_naturality f F y
    have hm := homMap_congr_functor (projectedBlocks_naturality f F) h₁ h₂ rfl rfl
    change (projectedBlocks (twistedMapOrdinal f ≫ F)).map x y ≫ eqToHom _ =
      (ordinalMap f ≫ projectedBlocks F).map x y
    exact hm.trans (Category.comp_id _)

/-- The coherent cone simplex commutes with every operator on the twisted
simplex, including its two moving faces and the mixed Homs to the apex. -/
private theorem simplexInCollage_naturality {D : SmallSimplicialCategory.{u}} {m n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (F : ordinal.{u} (n + n + 1) ⟶ D) :
    simplexInCollage hD (twistedMapOrdinal f ≫ F) =
      coneMap f ≫ simplexInCollage hD F := by
  apply (cancel_epi (coneEvaluationIso m).hom).mp
  change (coneEvaluationIso m).hom ≫ (coneEvaluationIso m).inv ≫
      correspondenceMapAlong _ _ (mixedMap_action hD _) =
    (coneEvaluationIso m).hom ≫ coneMap f ≫ (coneEvaluationIso n).inv ≫
      correspondenceMapAlong _ _ (mixedMap_action hD _)
  rw [Iso.hom_inv_id_assoc, ← Category.assoc (coneEvaluationIso m).hom]
  rw [show (coneEvaluationIso m).hom ≫ coneMap f =
      coneCorrespondenceMap f ≫ (coneEvaluationIso n).hom from
    homPresheafCorrespondenceMap_evaluation _ _ _ _ _ _ _ _]
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact coneCorrespondence_naturality hD f F

private theorem simplexInCollage_face {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) :
    coneFace n ≫ simplexInCollage hD F = projectedBlocks F ≫
      SimplicialPresheaf.Correspondence.inclusion (homPresheaf D hD) := by
  change coneFace n ≫ (coneEvaluationIso n).inv ≫
    correspondenceMapAlong (projectedBlocks F) (mixedMap hD F) (mixedMap_action hD F) = _
  rw [← enrichedHomPresheafEvaluation_inclusion (coneFace n) (coneTip n)]
  change (SimplicialPresheaf.Correspondence.inclusion (conePresheaf n) ≫
    (coneEvaluationIso n).hom) ≫ (coneEvaluationIso n).inv ≫ _ = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact correspondenceMapAlong_inclusion _ _ _

private theorem simplexInCollage_evaluation {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) :
    coneEvaluation n ≫ simplexInCollage hD F =
      correspondenceMapAlong (projectedBlocks F) (mixedMap hD F) (mixedMap_action hD F) := by
  change (coneEvaluationIso n).hom ≫ (coneEvaluationIso n).inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]

private theorem simplexInCollage_tip {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) :
    (simplexInCollage hD F).obj (coneTip n) = apex (homPresheaf D hD) := by
  have h := congrArg (fun G : asSCat (conePresheaf.{u} n) ⟶ _ ↦ G.obj (apex (conePresheaf n)))
    (coneEvaluationIso n).hom_inv_id
  change (coneEvaluationIso n).inv.obj (coneTip n) = apex (conePresheaf n) at h
  change (correspondenceMapAlong (projectedBlocks F) _ (mixedMap_action hD F)).obj
    ((coneEvaluationIso n).inv.obj (coneTip n)) = _
  rw [h]
  rfl

open MonoidalClosed (unitNatIso)

set_option backward.isDefEq.respectTransparency false in
private def pointCollageEvaluation {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B)
    (h : ∀ x, (P.value x).KanComplex) :
    EnrichedFunctor SSet.{u} (asSCat P) KanCat.{u}ᵒᵖ where
  obj x := match x with
    | .some x => (coherentKanPresheafLabel P h).obj x
    | .none => op onePointSpace.{u}
  map x y := match x, y with
    | .some x, .some y => (coherentKanPresheafLabel P h).map x y
    | .some x, .none => (unitNatIso.app (P.value x)).hom
    | .none, .some x => (reverseHomIsInitial P x).to _
    | .none, .none => eId SSet.{u} (op onePointSpace.{u})
  map_id := by
    intro x
    cases x
    · exact Category.id_comp _
    · exact (coherentKanPresheafLabel P h).map_id _
  map_comp := by
    intro x y z
    cases x <;> cases y <;> cases z
    case some.some.some x y z => exact (coherentKanPresheafLabel P h).map_comp x y z
    case some.some.none x y => exact kanPresheaf_action P h x y
    case some.none.none x =>
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨f, ⟨⟩⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (e_comp_id SSet.{u} ((coherentKanPresheafLabel P h).obj x) (op onePointSpace.{u})) d)
          ((unitNatIso.app (P.value x)).hom.app d f)).symm
    case none.none.none =>
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨⟩, ⟨⟩⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (e_comp_id SSet.{u} (op onePointSpace.{u}) (op onePointSpace.{u})) d)
          ((eId SSet.{u} (op onePointSpace.{u})).app d PUnit.unit)).symm
    all_goals
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
    all_goals first
      | exact f.property.elim
      | exact g.property.elim

private theorem pointCollageEvaluation_inclusion {B : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf B) (h : ∀ x, (P.value x).KanComplex) :
    (SimplicialPresheaf.Correspondence.inclusion P).comp SSet.{u} (pointCollageEvaluation P h) =
      coherentKanPresheafLabel P h := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro x y
  change (𝟙 _ ≫ (coherentKanPresheafLabel P h).map x y) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

private abbrev twoVariableKan {D : SmallSimplicialCategory.{u}}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) (x : product D) :
    ((homPresheaf D hD).value x).KanComplex := hD x.1 x.2.unop

private def kanConeSimplex {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) :
    EnrichedFunctor SSet.{u} (ordinal.{u} (n + 1)) KanCat.{u}ᵒᵖ :=
  (simplexInCollage hD F).comp SSet.{u}
    (pointCollageEvaluation (homPresheaf D hD) (twoVariableKan hD))

private theorem kanConeSimplex_evaluation {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) :
    (coneEvaluation n).comp SSet.{u} (kanConeSimplex hD F) =
      (correspondenceMapAlong (projectedBlocks F) (mixedMap hD F) (mixedMap_action hD F)).comp
        SSet.{u} (pointCollageEvaluation (homPresheaf D hD) (twoVariableKan hD)) := by
  rw [kanConeSimplex, ← EnrichedFunctor.comp_assoc]
  change (coneEvaluation n ≫ simplexInCollage hD F).comp SSet.{u} _ = _
  rw [simplexInCollage_evaluation]

private theorem kanConeSimplex_tip {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) :
    (kanConeSimplex hD F).obj (coneTip n) = op onePointSpace.{u} := by
  change (pointCollageEvaluation _ _).obj ((simplexInCollage hD F).obj (coneTip n)) = _
  rw [simplexInCollage_tip]
  rfl

private theorem kanConeSimplex_face {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) :
    (coneFace n).comp SSet.{u} (kanConeSimplex hD F) =
      (projectedBlocks F).comp SSet.{u} (coherentKanPresheafLabel _ (twoVariableKan hD)) := by
  rw [kanConeSimplex, ← EnrichedFunctor.comp_assoc]
  change (coneFace n ≫ simplexInCollage hD F).comp SSet.{u} _ = _
  rw [simplexInCollage_face]
  change ((projectedBlocks F).comp SSet.{u} _).comp SSet.{u} _ = _
  rw [EnrichedFunctor.comp_assoc, pointCollageEvaluation_inclusion]

private theorem kanConeSimplex_naturality {D : SmallSimplicialCategory.{u}} {m n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (F : ordinal.{u} (n + n + 1) ⟶ D) :
    kanConeSimplex hD (twistedMapOrdinal f ≫ F) =
      (coneMap f).comp SSet.{u} (kanConeSimplex hD F) := by
  unfold kanConeSimplex
  rw [simplexInCollage_naturality]
  exact EnrichedFunctor.comp_assoc _ _ _

private abbrev kanConeMap {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) :
    (Δ[n + 1] : SSet.{u + 1}) ⟶ SimplicialNerve (KanCat.{u}ᵒᵖ) :=
  SSet.yonedaEquiv.symm (kanConeSimplex hD F)

set_option backward.isDefEq.respectTransparency false in
private def pointExtensionSimplex {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) :
    (leftJoinExtensions rightSpacesPoint.{u}).obj (op ⦋n⦌) :=
  Under.homMk ((simplicialJoinStdIso n 0).hom ≫ kanConeMap hD F) (by
    change simplicialJoinInr (Δ[n] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
      (simplicialJoinStdIso n 0).hom ≫ kanConeMap hD F = rightSpacesPoint.{u}
    apply SSet.yonedaEquiv.injective
    unfold kanConeMap
    rw [← Category.assoc, simplicialJoinStdIso_inr, ← SSet.yonedaEquiv_naturality]
    let K := SimplicialNerve (KanCat.{u}ᵒᵖ)
    have h := (SSet.yonedaEquiv (X := K) (n := ⦋n + 1⦌)).apply_symm_apply
      (kanConeSimplex hD F)
    refine (congrArg (K.map (inr' ⦋n⦌ ⦋0⦌).op) h).trans ?_
    rw [EnrichedOver.yonedaEquiv_nervePoint]
    apply (simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ)).injective
    exact kanConeSimplex_tip hD F)

set_option backward.isDefEq.respectTransparency false in
private theorem pointExtensionSimplex_naturality {D : SmallSimplicialCategory.{u}} {m n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (F : ordinal.{u} (n + n + 1) ⟶ D) :
    pointExtensionSimplex hD (twistedMapOrdinal f ≫ F) =
      (leftJoinExtensions rightSpacesPoint.{u}).map f.op (pointExtensionSimplex hD F) := by
  apply Under.UnderMorphism.ext
  change (simplicialJoinStdIso m 0).hom ≫ kanConeMap hD (twistedMapOrdinal f ≫ F) =
    simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      (simplicialJoinStdIso n 0).hom ≫ kanConeMap hD F
  rw [← Category.assoc (simplicialJoinBifunctor.map _)]
  have hj := simplicialJoinStdIso_naturality.{u + 1} f (𝟙 ⦋0⦌)
  rw [show SSet.stdSimplex.{u + 1}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 1}) from
    SSet.stdSimplex.map_id _] at hj
  rw [hj, Category.assoc, kanConeMap, kanConeMap, kanConeSimplex_naturality]
  congr 1
  exact (SSet.yonedaEquiv_symm_naturality_left (enrichedOrdinalTailMap f) _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pointExtensionSimplex_projection {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) :
    (leftJoinExtensionsProjection rightSpacesPoint.{u}).app (op ⦋n⦌)
        (pointExtensionSimplex hD F) =
      (projectedBlocks F).comp SSet.{u} (coherentKanPresheafLabel _ (twoVariableKan hD)) := by
  change SSet.yonedaEquiv (simplicialJoinInl (Δ[n] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
    (simplicialJoinStdIso n 0).hom ≫ kanConeMap hD F) = _
  unfold kanConeMap
  rw [← Category.assoc, simplicialJoinStdIso_inl, ← SSet.yonedaEquiv_naturality]
  let K := SimplicialNerve (KanCat.{u}ᵒᵖ)
  have h := (SSet.yonedaEquiv (X := K) (n := ⦋n + 1⦌)).apply_symm_apply
    (kanConeSimplex hD F)
  exact (congrArg (K.map (inl' ⦋n⦌ ⦋0⦌).op) h).trans (kanConeSimplex_face hD F)

private def twistedToPointExtensions {X : SSet.{u}} {D : SmallSimplicialCategory.{u}}
    (ρ : X ⟶ simplicialNerveFunctor.obj D)
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) :
    LiftValues.obj (twistedArrow X) ⟶ leftJoinExtensions rightSpacesPoint.{u} where
  app d := ↾fun s ↦ pointExtensionSimplex hD (n := d.unop.len)
    (ρ.app (op (twistedArrowOrdinal.obj d.unop)) s.down)
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro s
    rcases d with ⟨⟨n⟩⟩
    rcases e with ⟨⟨m⟩⟩
    let δ := twistedArrowOrdinal.map f.unop
    have h := ConcreteCategory.congr_hom (ρ.naturality δ.op) s.down
    change pointExtensionSimplex hD (ρ.app _ (X.map δ.op s.down)) =
      (leftJoinExtensions rightSpacesPoint.{u}).map f
        (pointExtensionSimplex hD (ρ.app _ s.down))
    have h' : ρ.app (op ⦋m + m + 1⦌) (X.map δ.op s.down) =
      twistedMapOrdinal f.unop ≫ (ρ.app (op ⦋n + n + 1⦌) s.down) := h
    exact (congrArg (pointExtensionSimplex hD) h').trans
      (pointExtensionSimplex_naturality hD f.unop _)

private abbrev twistedHomLabel {D : SmallSimplicialCategory.{u}}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) :=
  coherentKanPresheafLabel (homPresheaf D hD) (twoVariableKan hD)

private theorem reverseTwistedHomLabel {D : SmallSimplicialCategory.{u}}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) :
    reverseKanLabel (twistedHomLabel hD) =
      (turnProduct D).comp SSet.{u} (coherentTwoVariableHom D hD) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro x y
  exact (Category.comp_id _).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
private theorem doubleReverse {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (G : ordinal.{u} n ⟶ D) :
    revForward ⦋n⦌ ≫ opHom (revForward ⦋n⦌ ≫ opHom G) ≫ opOpHom D = G := by
  let E := NativeCoherentOpposite.enrichedOp.{u}
  have h := NativeCoherentOpposite.involution.{u}.hom.naturality G
  change E.map (E.map G) ≫ opOpHom D = opOpHom (ordinal n) ≫ G at h
  change revForward ⦋n⦌ ≫ E.map (revForward ⦋n⦌ ≫ E.map G) ≫ opOpHom D = _
  rw [Functor.map_comp, Category.assoc, h]
  have he : revForward ⦋n⦌ ≫ E.map (revForward ⦋n⦌) ≫ opOpHom (ordinal n) =
      𝟙 (ordinal n) := (NativeCoherentOpposite.stdOppositeIso ⦋n⦌).hom_inv_id
  rw [← Category.assoc, ← Category.assoc]
  exact (congrArg (fun t ↦ t ≫ G) ((Category.assoc _ _ _).trans he)).trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
private theorem reverseProjectedBlocks {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (F G : ordinal.{u} n ⟶ D) :
    revForward ⦋n⦌ ≫ opHom (pair F (revForward ⦋n⦌ ≫ opHom G)) ≫ turnProduct D =
      pair (revForward ⦋n⦌ ≫ opHom F) G := by
  let E := NativeCoherentOpposite.enrichedOp.{u}
  let p := pair F (revForward ⦋n⦌ ≫ opHom G)
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit (EnrichedOp D) D)
  · change (revForward ⦋n⦌ ≫ E.map p ≫ turnProduct D) ≫ π₁ (EnrichedOp D) D =
      pair (revForward ⦋n⦌ ≫ opHom F) G ≫ π₁ (EnrichedOp D) D
    simp only [Category.assoc, turnProduct, pair_π₁]
    change revForward ⦋n⦌ ≫ E.map p ≫ E.map (π₁ _ _) = _
    rw [← Functor.map_comp, pair_π₁]
    rfl
  · change (revForward ⦋n⦌ ≫ E.map p ≫ turnProduct D) ≫ π₂ (EnrichedOp D) D =
      pair (revForward ⦋n⦌ ≫ opHom F) G ≫ π₂ (EnrichedOp D) D
    simp only [Category.assoc, turnProduct, pair_π₂]
    change revForward ⦋n⦌ ≫ E.map p ≫ E.map (π₂ _ _) ≫ opOpHom D = _
    rw [← Category.assoc (E.map p), ← Functor.map_comp, pair_π₂]
    exact doubleReverse G

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeLabel_simplex {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F G : ordinal.{u} n ⟶ D) :
    SSet.opObjEquiv ((simplicialNerveOppositeIso KanCat.{u}).inv.app (op ⦋n⦌)
      ((pair F (revForward ⦋n⦌ ≫ opHom G)).comp SSet.{u} (twistedHomLabel hD))) =
    (pair (revForward ⦋n⦌ ≫ opHom F) G).comp SSet.{u} (coherentTwoVariableHom D hD) := by
  rw [inverseOppositeNerve_comp, reverseTwistedHomLabel, ← EnrichedFunctor.comp_assoc]
  change ((revForward ⦋n⦌ ≫ opHom (pair F (revForward ⦋n⦌ ≫ opHom G))) ≫
    turnProduct D).comp SSet.{u} (coherentTwoVariableHom D hD) = _
  rw [Category.assoc, reverseProjectedBlocks]

end TwistedYoneda

/-- The two projections of the opposite of the original base, in their
original order. -/
def reverseEndBase (X : SSet.{u}) : (X ⨯ X.op).op ⟶ X.op ⊗ X :=
  lift (opFunctor.map (prod.fst : X ⨯ X.op ⟶ X))
    (opFunctor.map (prod.snd : X ⨯ X.op ⟶ X.op) ≫ (opFunctorCompOpFunctorIso.app X).hom)

/-- The printed two-variable Hom on the lift of the opposite original base. -/
def leftYonedaLabel (X : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1,u}).obj (X ⨯ X.op).op ⟶ spaces.{u} :=
  LiftValues.map (reverseEndBase X) ≫ printedYonedaMap X

/-- The classification of the original two-variable projection by the printed
two-variable Yoneda diagram, expressed over the same lifted opposite base. -/
def twistedProjectionClassifiedByPrintedYoneda (X : SSet.{u}) : Prop :=
  LeftFibrationCovariantZigzag
    (Over.mk (LiftValues.map (opFunctor.map (twistedArrowProjection X))))
    (Over.mk (pullback.snd pointedSpacesProjection (leftYonedaLabel X)))

/-- The corresponding exact target comparison, with both original diagrams
on the factors of the opposite base. -/
def endTargetClassifiedByPrintedYoneda {K C : SSet.{u}} (Z E : K ⟶ C) : Prop :=
  LeftFibrationCovariantZigzag
    (Over.mk (LiftValues.map (opFunctor.map (endTargetFibration Z E).hom)))
    (Over.mk (pullback.snd pointedSpacesProjection
      (LiftValues.map (opFunctor.map (endBaseMap Z E)) ≫ leftYonedaLabel C)))

theorem reverseEndBase_naturality {K C : SSet.{u}} (Z E : K ⟶ C) :
    opFunctor.map (endBaseMap Z E) ≫ reverseEndBase C =
      reverseEndBase K ≫ (opFunctor.map Z ⊗ₘ E) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [reverseEndBase, Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc]
    rw [← Functor.map_comp, endBaseMap, prod.lift_fst, Functor.map_comp]
  · simp only [reverseEndBase, Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc]
    rw [← Functor.map_comp_assoc, endBaseMap, prod.lift_snd, Functor.map_comp, Category.assoc]
    exact congrArg (opFunctor.map (prod.snd : K ⨯ K.op ⟶ K.op) ≫ ·)
      (opFunctorCompOpFunctorIso.hom.naturality E)

/-- Restricting the printed label to the original end base applies
`Zᵒᵖ` on the first coordinate and `E` on the second. -/
theorem leftYonedaLabel_endBaseMap {K C : SSet.{u}} (Z E : K ⟶ C) :
    SSet.uliftFunctor.{u + 1,u}.map (opFunctor.map (endBaseMap Z E)) ≫ leftYonedaLabel C =
      SSet.uliftFunctor.{u + 1,u}.map (reverseEndBase K) ≫
        SSet.uliftFunctor.{u + 1,u}.map (opFunctor.map Z ⊗ₘ E) ≫ printedYonedaMap C := by
  simp only [leftYonedaLabel, ← Functor.map_comp_assoc, reverseEndBase_naturality]

set_option backward.isDefEq.respectTransparency false in
/-- Base change of the twisted projection classification to the original
end target in the GHN square. -/
theorem endTarget_classified_of_twistedProjection {K C : SSet.{u}} [C.Quasicategory]
    (Z E : K ⟶ C) (h : twistedProjectionClassifiedByPrintedYoneda C) :
    endTargetClassifiedByPrintedYoneda Z E := by
  let b := LiftValues.map (opFunctor.map (endBaseMap Z E))
  let q := LiftValues.map (opFunctor.map (twistedArrowProjection C))
  let p := LiftValues.map (opFunctor.map (endTargetFibration Z E).hom)
  let P := Over.mk q
  let Q := Over.mk (pullback.snd pointedSpacesProjection (leftYonedaLabel C))
  let : SSet.opFunctor.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let pb := ((IsPullback.of_hasPullback (twistedArrowProjection C) (endBaseMap Z E)).map
    SSet.opFunctor).map LiftValues
  let e : Over.mk p ≅ (Over.pullback b).obj P :=
    Over.isoMk pb.isoPullback pb.isoPullback_hom_snd
  have hp : leftFibrations p := by
    apply (leftFibrations_iff_op_rightFibrations _).2
    change rightFibrations (LiftValues.map (opFunctor.map (opFunctor.map (endTargetFibration Z E).hom)))
    exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations _).1
      ((rightFibrations_iff_op_leftFibrations _).1 (rightFibrations_endTarget Z E)))
  have hz : LeftFibrationCovariantZigzag ((Over.pullback b).obj P) ((Over.pullback b).obj Q) :=
    zigzag_pullback b h
  let T := Over.mk pointedSpacesProjection
  let e' := (Over.pullbackComp b (leftYonedaLabel C)).app T
  have hq : leftFibrations ((Over.pullback (b ≫ leftYonedaLabel C)).obj T).hom :=
    leftFibrations.pullback_snd _ _ (leftFibrations_pointedSpacesProjection)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (LeftFibrationCovariantZigzag.of_iso e.symm hp))
    (Relation.EqvGen.trans _ _ _ hz (LeftFibrationCovariantZigzag.of_iso e'.symm hq))

/-- The opposite of the printed two-variable Hom on the lifted original base. -/
def rightYonedaLabel (X : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1,u}).obj (X ⨯ X.op) ⟶ spaces.{u}.op :=
  (opFunctorCompOpFunctorIso.app (LiftValues.obj (X ⨯ X.op))).inv ≫
    opFunctor.map (leftYonedaLabel X)

namespace TwistedYoneda

open NativeCoherentOpposite (revForward opHom)

private theorem reverseEndBase_app (X : SSet.{u}) (n : ℕ)
    (b : (X ⨯ X.op).obj (op ⦋n⦌)) :
    (reverseEndBase X).app (op ⦋n⦌) (SSet.opObjEquiv.symm b) =
      (SSet.opObjEquiv.symm ((prod.fst : X ⨯ X.op ⟶ X).app (op ⦋n⦌) b),
        SSet.opObjEquiv ((prod.snd : X ⨯ X.op ⟶ X.op).app (op ⦋n⦌) b)) := by
  rfl

private theorem rightYonedaLabel_app (X : SSet.{u}) (n : ℕ)
    (b : (X ⨯ X.op).obj (op ⦋n⦌)) :
    SSet.opObjEquiv ((rightYonedaLabel X).app (op ⦋n⦌) (ULift.up b)) =
      (printedYonedaMap X).app (op ⦋n⦌)
        (ULift.up ((reverseEndBase X).app (op ⦋n⦌) (SSet.opObjEquiv.symm b))) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rightYonedaLabel_raw_app (X : SSet.{u}) (n : ℕ)
    (b : (X ⨯ X.op).obj (op ⦋n⦌)) :
    ((rightYonedaLabel X ≫ (simplicialNerveOppositeIso KanCat.{u}).hom).app (op ⦋n⦌))
      (ULift.up b) =
      (SimplicialCategoryProduct.pair
        ((topUnit X).app (op ⦋n⦌) ((prod.fst : X ⨯ X.op ⟶ X).app (op ⦋n⦌) b))
        (revForward ⦋n⦌ ≫ opHom ((topUnit X).app (op ⦋n⦌)
          (SSet.opObjEquiv ((prod.snd : X ⨯ X.op ⟶ X.op).app (op ⦋n⦌) b))))).comp
        SSet.{u} (twistedHomLabel (rsKan X)) := by
  let e := simplicialNerveOppositeIso KanCat.{u}
  apply ((e.app (op ⦋n⦌)).toEquiv.symm).injective
  apply SSet.opObjEquiv.injective
  let F := (topUnit X).app (op ⦋n⦌) ((prod.fst : X ⨯ X.op ⟶ X).app (op ⦋n⦌) b)
  let G := (topUnit X).app (op ⦋n⦌)
    (SSet.opObjEquiv ((prod.snd : X ⨯ X.op ⟶ X.op).app (op ⦋n⦌) b))
  change SSet.opObjEquiv (e.inv.app _ (e.hom.app _ ((rightYonedaLabel X).app _ (ULift.up b)))) =
    SSet.opObjEquiv (e.inv.app _ ((SimplicialCategoryProduct.pair F
      (revForward ⦋n⦌ ≫ opHom G)).comp SSet.{u} (twistedHomLabel (rsKan X))))
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, e.hom_inv_id]
  change SSet.opObjEquiv ((rightYonedaLabel X).app (op ⦋n⦌) (ULift.up b)) = _
  rw [rightYonedaLabel_app, reverseEndBase_app, printedYonedaMap_simplex, oppositeLabel_simplex]
  rfl

private abbrev originalToPointExtensions (X : SSet.{u}) :
    LiftValues.obj (twistedArrow X) ⟶ leftJoinExtensions rightSpacesPoint.{u} :=
  twistedToPointExtensions (topUnit X) (rsKan X)

set_option backward.isDefEq.respectTransparency false in
private theorem originalToPointExtensions_projection (X : SSet.{u}) :
    originalToPointExtensions X ≫ leftJoinExtensionsProjection rightSpacesPoint.{u} =
      LiftValues.map (twistedArrowProjection X) ≫ rightYonedaLabel X ≫
        (simplicialNerveOppositeIso KanCat.{u}).hom := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨a⟩
  let H : ordinal.{u} (n + n + 1) ⟶ realizationSingularCategory X :=
    (topUnit X).app (op (twistedArrowOrdinal.obj ⦋n⦌)) a
  let F := sourceFace n ≫ H
  let G := cosimplicialThickening.{u}.map (inr' ⦋n⦌ ⦋n⦌) ≫ H
  let b := (twistedArrowProjection X).app (op ⦋n⦌) a
  change (leftJoinExtensionsProjection rightSpacesPoint.{u}).app (op ⦋n⦌)
    (pointExtensionSimplex (rsKan X) H) =
      (rightYonedaLabel X ≫ (simplicialNerveOppositeIso KanCat.{u}).hom).app (op ⦋n⦌) (ULift.up b)
  rw [pointExtensionSimplex_projection, rightYonedaLabel_raw_app]
  have hF : (topUnit X).app (op ⦋n⦌) ((prod.fst : X ⨯ X.op ⟶ X).app (op ⦋n⦌) b) = F := by
    change (topUnit X).app _ ((prod.fst : X ⨯ X.op ⟶ X).app _
      ((twistedArrowProjection X).app _ a)) = _
    have hs := ConcreteCategory.congr_hom (NatTrans.congr_app (twistedArrowProjection_fst X)
      (op ⦋n⦌)) a
    exact (congrArg ((topUnit X).app (op ⦋n⦌)) hs).trans
      (ConcreteCategory.congr_hom ((topUnit X).naturality (inl' ⦋n⦌ ⦋n⦌).op) a)
  have hG : (topUnit X).app (op ⦋n⦌) (SSet.opObjEquiv
      ((prod.snd : X ⨯ X.op ⟶ X.op).app (op ⦋n⦌) b)) = G := by
    change (topUnit X).app _ (SSet.opObjEquiv ((prod.snd : X ⨯ X.op ⟶ X.op).app _
      ((twistedArrowProjection X).app _ a))) = _
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, twistedArrowProjection_snd,
      twistedArrowTarget_app]
    exact ConcreteCategory.congr_hom ((topUnit X).naturality (inr' ⦋n⦌ ⦋n⦌).op) a
  have hP : projectedBlocks H = SimplicialCategoryProduct.pair F (revForward ⦋n⦌ ≫ opHom G) := by
    change SimplicialCategoryProduct.pair F ((revForward ⦋n⦌ ≫ NativeCoherentOpposite.enrichedOp.map
      (cosimplicialThickening.map (inr' ⦋n⦌ ⦋n⦌))) ≫ NativeCoherentOpposite.enrichedOp.map H) =
        SimplicialCategoryProduct.pair F (revForward ⦋n⦌ ≫ NativeCoherentOpposite.enrichedOp.map G)
    rw [Category.assoc, ← Functor.map_comp]
  rw [hP, hF, hG]

private abbrev rightMappingFreeFace {X : SSet.{u}} (x y : X _⦋0⦌) :=
  pullback.fst (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

private abbrev rightMappingConeModel {X : SSet.{u}} (x y : X _⦋0⦌) {n : ℕ}
    (s : (LeanFormalizations.Quasicategories.rightMappingSpace x y).obj (op ⦋n⦌)) :
    ordinal.{u} (n + 1) ⟶ realizationSingularCategory X :=
  (topUnit X).app (op ⦋n + 1⦌)
    (SSet.yonedaEquiv (pointOvercategorySimplexMap (y := y) ⦋n⦌
      ((rightMappingFreeFace x y).app (op ⦋n⦌) s)))

set_option backward.isDefEq.respectTransparency false in
private theorem originalToPointExtensions_rightMapping_app {X : SSet.{u}}
    (x y : X _⦋0⦌) {n : ℕ} (s : (LeanFormalizations.Quasicategories.rightMappingSpace x y).obj (op ⦋n⦌)) :
    (originalToPointExtensions X).app (op ⦋n⦌) (ULift.up
      ((rightMappingSpaceToTwistedArrowFiber x y ≫ twistedArrowFiberInclusion x y).app (op ⦋n⦌) s)) =
      pointExtensionSimplex (rsKan X) (collapseTargetFunctor n ≫ rightMappingConeModel x y s) := by
  rw [rightMappingSpaceToTwistedArrowFiber_inclusion]
  change pointExtensionSimplex (rsKan X) ((topUnit X).app (op ⦋n + n + 1⦌)
    (collapseOvercategorySimplex ⦋n⦌ ((rightMappingFreeFace x y).app (op ⦋n⦌) s))) = _
  unfold collapseOvercategorySimplex
  rw [← SSet.yonedaEquiv_naturality]
  exact congrArg (pointExtensionSimplex (rsKan X)) (ConcreteCategory.congr_hom
    ((topUnit X).naturality (collapseTwistedOrdinal.app ⦋n⦌).op) _)

end TwistedYoneda

set_option backward.isDefEq.respectTransparency false in
private def pointedExtensionPullbackIso {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}.op) :
    coherentPointedRightUnstraightening b ≅
      Over.mk (pullback.snd (leftJoinExtensionsProjection rightSpacesPoint.{u})
        (b ≫ (simplicialNerveOppositeIso KanCat.{u}).hom)) := by
  let q := SSet.opFunctor.map pointedSpacesProjection.{u}
  let p := leftJoinExtensionsProjection rightSpacesPoint.{u}
  let e := RelativeNerve.pointedSpacesSliceOppositeIso.{u} ≪≫ simplicialOvercategoryIsoShared _
  let E := simplicialNerveOppositeIso KanCat.{u}
  have he : e.hom ≫ p = q ≫ E.hom := by
    change (RelativeNerve.pointedSpacesSliceOppositeIso.hom ≫
      (simplicialOvercategoryIsoShared rightSpacesPoint.{u}).hom) ≫ p = _
    rw [Category.assoc, simplicialOvercategoryIsoShared_projection,
      RelativeNerve.pointedSpacesSliceOppositeIso_projection]
  let pb : IsPullback (pullback.fst q b ≫ e.hom) (pullback.snd q b) p (b ≫ E.hom) :=
    (IsPullback.of_hasPullback q b).of_iso (Iso.refl _) e (Iso.refl _) E
      (by simp) (by simp) he.symm (by simp)
  exact coherentPointedRightUnstraighteningIso b ≪≫
    Over.isoMk pb.isoPullback pb.isoPullback_hom_snd

/-- The right cone on the actual lifted twisted-arrow projection gives a map
to the coherent pointed unstraightening of the printed two-variable label. -/
def twistedProjectionYonedaMap (X : SSet.{u}) :
    Over.mk ((SSet.uliftFunctor.{u + 1,u}).map (twistedArrowProjection X)) ⟶
      coherentPointedRightUnstraightening (rightYonedaLabel X) :=
  Over.homMk (V := Over.mk (pullback.snd (leftJoinExtensionsProjection rightSpacesPoint.{u})
    (rightYonedaLabel X ≫ (simplicialNerveOppositeIso KanCat.{u}).hom)))
    (pullback.lift (TwistedYoneda.originalToPointExtensions X)
    (LiftValues.map (twistedArrowProjection X)) (TwistedYoneda.originalToPointExtensions_projection X))
    (pullback.lift_snd _ _ _) ≫ (pointedExtensionPullbackIso (rightYonedaLabel X)).inv

set_option backward.isDefEq.respectTransparency false in
private theorem rightYonedaLabel_op (X : SSet.{u}) :
    SSet.opFunctor.map (rightYonedaLabel X) ≫
      (SSet.opFunctorCompOpFunctorIso.app (spaces.{u})).hom = leftYonedaLabel X := by
  let e := SSet.opFunctorCompOpFunctorIso.{u + 1}
  let S := LiftValues.obj (X ⨯ X.op)
  change SSet.opFunctor.map ((e.app S).inv ≫ SSet.opFunctor.map (leftYonedaLabel X)) ≫
    (e.app (spaces.{u})).hom = _
  have hn : SSet.opFunctor.map (SSet.opFunctor.map (leftYonedaLabel X)) ≫
      (e.app (spaces.{u})).hom = (e.app S.op).hom ≫ leftYonedaLabel X :=
    e.hom.naturality (leftYonedaLabel X)
  rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc]
  have he : SSet.opFunctor.map (e.app S).inv ≫ (e.app S.op).hom = 𝟙 S.op := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  rw [he]
  exact Category.id_comp (leftYonedaLabel X)

set_option backward.isDefEq.respectTransparency false in
private def twistedYonedaOppositePullbackIso (X : SSet.{u}) :
    (overOpFunctor _).obj (coherentPointedRightUnstraightening (rightYonedaLabel X)) ≅
      Over.mk (pullback.snd pointedSpacesProjection (leftYonedaLabel X)) := by
  let S := LiftValues.obj (X ⨯ X.op)
  let a := leftYonedaLabel X
  let b := rightYonedaLabel X
  let p := pointedSpacesProjection.{u}
  let O := SSet.opFunctor.{u + 1}
  let q := O.map p
  let e := SSet.opFunctorCompOpFunctorIso.{u + 1}
  let r := coherentPointedRightUnstraighteningIso b
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let pb : IsPullback (O.map (pullback.fst q b) ≫ (e.app _).hom)
      (O.map (pullback.snd q b)) p a :=
    ((IsPullback.of_hasPullback q b).map O).of_iso (Iso.refl _) (e.app _)
      (Iso.refl S.op) (e.app (spaces.{u})) (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm) (e.hom.naturality p)
      ((rightYonedaLabel_op X).trans (Category.id_comp _).symm)
  exact (overOpFunctor S).mapIso r ≪≫ Over.isoMk pb.isoPullback pb.isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise equivalence test for the explicit cone map gives the
classification on the lifted opposite base used by the end comparison. -/
theorem twistedProjectionClassifiedByPrintedYoneda_of_pointwise (X : SSet.{u}) [X.Quasicategory]
    (h : RightFibrationPointwiseEquivalence (twistedProjectionYonedaMap X)) :
    twistedProjectionClassifiedByPrintedYoneda X := by
  let S := LiftValues.obj (X ⨯ X.op)
  let P := Over.mk (LiftValues.map (twistedArrowProjection X))
  let Q := coherentPointedRightUnstraightening (rightYonedaLabel X)
  let r := coherentPointedRightUnstraighteningIso (rightYonedaLabel X)
  let e := twistedYonedaOppositePullbackIso X
  let f := twistedProjectionYonedaMap X
  let R := overOpFunctor S
  have hp : rightFibrations P.hom := rightFibrations_ulift (rightFibrations_twistedArrowProjection X)
  have hq' : rightFibrations (pullback.snd (SSet.opFunctor.map pointedSpacesProjection)
      (rightYonedaLabel X)) :=
    rightFibrations.pullback_snd _ _
      ((leftFibrations_iff_op_rightFibrations _).1 leftFibrations_pointedSpacesProjection)
  have hq : rightFibrations Q.hom :=
    (rightFibrations.arrow_mk_iso_iff (Arrow.isoMk ((Over.forget S).mapIso r) (Iso.refl _)
      (by simpa using r.hom.w))).2 hq'
  have he : covariantHEquivalences S.op (R.map f) :=
    (contravariantHEquivalences_iff f).1
      (contravariantHEquivalences_of_rightFibrationPointwiseEquivalence f hp hq h)
  have hz : LeftFibrationCovariantZigzag (R.obj P) (R.obj Q) :=
    Relation.EqvGen.rel _ _ ⟨(rightFibrations_iff_op_leftFibrations _).1 hp,
      (rightFibrations_iff_op_leftFibrations _).1 hq, R.map f, he⟩
  have hEnd : leftFibrations (pullback.snd pointedSpacesProjection (leftYonedaLabel X)) :=
    leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection
  exact Relation.EqvGen.trans _ _ _ hz (LeftFibrationCovariantZigzag.of_iso e hEnd)

private abbrev endVertex {X : SSet.{u}} (x y : X _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ X ⨯ X.op :=
  prod.lift (SSet.const x) (SSet.const (SSet.opObjEquiv.symm y))

/-- The lifted vertex of the original product at which the twisted fiber
consists of arrows from `x` to `y`. -/
def twistedYonedaBaseVertex {X : SSet.{u}} (x y : X _⦋0⦌) :
    (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1,u}).obj (X ⨯ X.op) :=
  (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ LiftValues.map (endVertex x y)

set_option backward.isDefEq.respectTransparency false in
private theorem twistedYonedaSourceFiberPullback {X : SSet.{u}} (x y : X _⦋0⦌) :
    IsPullback (LiftValues.map (twistedArrowFiberInclusion x y))
      (LiftValues.map (pullback.snd (twistedArrowProjection X) (endVertex x y)) ≫
        (uliftStdIso.{u, u + 1} ⦋0⦌).hom)
      (LiftValues.map (twistedArrowProjection X)) (twistedYonedaBaseVertex x y) := by
  let e := uliftStdIso.{u, u + 1} ⦋0⦌
  let f := twistedArrowProjection X
  let v := endVertex x y
  exact ((IsPullback.of_hasPullback f v).map LiftValues).of_iso
    (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (Category.comp_id _ |>.trans (Category.id_comp _).symm) (Category.id_comp _).symm
    (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    (by
      change LiftValues.map v ≫ 𝟙 _ = e.hom ≫ e.inv ≫ LiftValues.map v
      rw [Category.comp_id, Iso.hom_inv_id_assoc])

private def twistedYonedaSourceFiberIso {X : SSet.{u}} (x y : X _⦋0⦌) :
    LiftValues.obj (twistedArrowFiber x y) ≅
      pullback (LiftValues.map (twistedArrowProjection X)) (twistedYonedaBaseVertex x y) :=
  (twistedYonedaSourceFiberPullback x y).isoPullback

/-- The original right mapping space maps to the strict lifted twisted
fiber by the Book's fixed-target comparison. -/
def twistedYonedaRightMappingToFiber {X : SSet.{u}} (x y : X _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1,u}).obj (LeanFormalizations.Quasicategories.rightMappingSpace x y) ⟶
      pullback ((SSet.uliftFunctor.{u + 1,u}).map (twistedArrowProjection X))
        (twistedYonedaBaseVertex x y) :=
  LiftValues.map (rightMappingSpaceToTwistedArrowFiber x y) ≫ (twistedYonedaSourceFiberIso x y).hom

set_option backward.isDefEq.respectTransparency false in
private theorem twistedYonedaRightMappingToFiber_fst {X : SSet.{u}} (x y : X _⦋0⦌) :
    twistedYonedaRightMappingToFiber x y ≫
        pullback.fst (LiftValues.map (twistedArrowProjection X)) (twistedYonedaBaseVertex x y) =
      LiftValues.map (rightMappingSpaceToTwistedArrowFiber x y ≫ twistedArrowFiberInclusion x y) := by
  change (LiftValues.map (rightMappingSpaceToTwistedArrowFiber x y) ≫ _) ≫ _ = _
  rw [Category.assoc]
  exact (congrArg (LiftValues.map (rightMappingSpaceToTwistedArrowFiber x y) ≫ ·)
    (twistedYonedaSourceFiberPullback x y).isoPullback_hom_fst).trans (LiftValues.map_comp _ _).symm

private theorem twistedYonedaRightMappingToFiber_geometric {X : SSet.{u}} [X.Quasicategory]
    (x y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (twistedYonedaRightMappingToFiber x y) := by
  apply simplicialGeometricWeakEquivalences.comp_mem
  · exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_rightMappingSpaceToTwistedArrowFiber x y))
  · exact simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance

set_option backward.isDefEq.respectTransparency false in
private theorem twistedYonedaBaseVertex_surjective {X : SSet.{u}}
    (v : (Δ[0] : SSet.{u + 1}) ⟶ LiftValues.obj (X ⨯ X.op)) :
    ∃ x y : X _⦋0⦌, v = twistedYonedaBaseVertex x y := by
  let e := uliftStdIso.{u, u + 1} ⦋0⦌
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  let w := ff.preimage (e.hom ≫ v)
  let x := SSet.yonedaEquiv (w ≫ prod.fst)
  let y := SSet.opObjEquiv (SSet.yonedaEquiv (w ≫ prod.snd))
  have hw : endVertex x y = w := by
    apply prod.hom_ext
    · rw [prod.lift_fst, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    · rw [prod.lift_snd]
      change SSet.const (SSet.opObjEquiv.symm (SSet.opObjEquiv
        (SSet.yonedaEquiv (w ≫ prod.snd)))) = _
      rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  refine ⟨x, y, ?_⟩
  change v = e.inv ≫ LiftValues.map (endVertex x y)
  rw [hw, ff.map_preimage, Iso.inv_hom_id_assoc]

/-- The map on the actual strict fiber of the lifted twisted projection. -/
abbrev twistedYonedaVertexFiberMap {X : SSet.{u}} (x y : X _⦋0⦌) :=
  vertexFiberMap _ _ (twistedProjectionYonedaMap X).left (twistedProjectionYonedaMap X).w
    (twistedYonedaBaseVertex x y)

private abbrev rawRightLabel (X : SSet.{u}) :=
  rightYonedaLabel X ≫ (simplicialNerveOppositeIso KanCat.{u}).hom

private abbrev twistedYonedaKanVertex {X : SSet.{u}} (x y : X _⦋0⦌) :=
  SSet.yonedaEquiv (twistedYonedaBaseVertex x y ≫ rawRightLabel X)

open TwistedYoneda in
private abbrev yonedaModelVertex {X : SSet.{u}} (x : X _⦋0⦌) :
    realizationSingularCategory X :=
  coherentNerveVertexEquiv _ ((topUnit X).app (op ⦋0⦌) x)

set_option backward.isDefEq.respectTransparency false in
private theorem twistedYonedaKanVertex_eq {X : SSet.{u}} (x y : X _⦋0⦌) :
    twistedYonedaKanVertex x y = (simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ)).symm
      (op (⟨yonedaModelVertex x ⟶[SSet.{u}] yonedaModelVertex y, rsKan X _ _⟩ : KanCat.{u})) := by
  let b := SSet.yonedaEquiv (endVertex x y)
  have hw : SSet.yonedaEquiv (twistedYonedaBaseVertex x y) = ULift.up b := rfl
  have hx : (prod.fst : X ⨯ X.op ⟶ X).app (op ⦋0⦌) b = x := by
    rw [← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (prod.lift (SSet.const x)
      (SSet.const (SSet.opObjEquiv.symm y)) ≫ prod.fst) = _
    rw [prod.lift_fst, SSet.yonedaEquiv_const]
  have hy : SSet.opObjEquiv ((prod.snd : X ⨯ X.op ⟶ X.op).app (op ⦋0⦌) b) = y := by
    change SSet.opObjEquiv ((prod.snd : X ⨯ X.op ⟶ X.op).app _ (SSet.yonedaEquiv (endVertex x y))) = _
    rw [← SSet.yonedaEquiv_comp]
    change SSet.opObjEquiv (SSet.yonedaEquiv (prod.lift (SSet.const x)
      (SSet.const (SSet.opObjEquiv.symm y)) ≫ prod.snd)) = _
    rw [prod.lift_snd, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  unfold twistedYonedaKanVertex rawRightLabel
  rw [SSet.yonedaEquiv_comp, hw, TwistedYoneda.rightYonedaLabel_raw_app, hx, hy]
  apply (simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ)).injective
  rw [Equiv.apply_symm_apply]
  change op (⟨(((topUnit X).app (op ⦋0⦌) x).obj ⟨⟨0⟩⟩ ⟶[SSet.{u}]
    ((topUnit X).app (op ⦋0⦌) y).obj ⟨⟨0⟩⟩), rsKan X _ _⟩ : KanCat.{u}) = _
  rw [← coherentNerveVertexEquiv_eval, ← coherentNerveVertexEquiv_eval]

private abbrev rightSpacesPointVertex := SSet.yonedaEquiv rightSpacesPoint.{u}

private theorem rightSpacesPoint_eq_const :
    rightSpacesPoint.{u} = SSet.const rightSpacesPointVertex.{u} := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
private def twistedYonedaTargetFiberIso {X : SSet.{u}} (x y : X _⦋0⦌) :
    pullback (coherentPointedRightUnstraightening (rightYonedaLabel X)).hom
      (twistedYonedaBaseVertex x y) ≅
    LeanFormalizations.Quasicategories.rightMappingSpace
      (twistedYonedaKanVertex x y) rightSpacesPointVertex.{u} := by
  let w := twistedYonedaBaseVertex x y
  let a := rawRightLabel X
  let p := leftJoinExtensionsProjection rightSpacesPoint.{u}
  let e := pointedExtensionPullbackIso (rightYonedaLabel X)
  have hw : w ≫ a = SSet.const (twistedYonedaKanVertex x y) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  exact ((Over.forget (Δ[0] : SSet.{u + 1})).mapIso ((Over.pullback w).mapIso e)) ≪≫
    pullbackLeftPullbackSndIso p a w ≪≫ pullback.congrHom rfl hw ≪≫
      eqToIso (congrArg (fun z ↦ pullback (leftJoinExtensionsProjection z)
        (SSet.const (twistedYonedaKanVertex x y))) rightSpacesPoint_eq_const)

private theorem pointExtensionFiber_transport_fst {Y : SSet.{u}} {p q w w' : (Δ[0] : SSet.{u}) ⟶ Y}
    (hp : p = q) (hw : w = w') :
    (eqToHom (by subst q w'; rfl) :
      pullback (leftJoinExtensionsProjection p) w ⟶ pullback (leftJoinExtensionsProjection q) w') ≫
        pullback.fst (leftJoinExtensionsProjection q) w' =
      pullback.fst (leftJoinExtensionsProjection p) w ≫ eqToHom (congrArg leftJoinExtensions hp) := by
  subst q w'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem twistedYonedaTargetFiberIso_fst {X : SSet.{u}} (x y : X _⦋0⦌) :
    (twistedYonedaTargetFiberIso x y).hom ≫
      pullback.fst (leftJoinExtensionsProjection (SSet.const rightSpacesPointVertex.{u}))
        (SSet.const (twistedYonedaKanVertex x y)) =
      pullback.fst (coherentPointedRightUnstraightening (rightYonedaLabel X)).hom
          (twistedYonedaBaseVertex x y) ≫
        (pointedExtensionPullbackIso (rightYonedaLabel X)).hom.left ≫
        pullback.fst (leftJoinExtensionsProjection rightSpacesPoint.{u}) (rawRightLabel X) ≫
        eqToHom (congrArg leftJoinExtensions rightSpacesPoint_eq_const) := by
  unfold twistedYonedaTargetFiberIso
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [pointExtensionFiber_transport_fst rightSpacesPoint_eq_const rfl]
  simp only [pullback.congrHom_hom, pullback.lift_fst_assoc, Category.comp_id,
    pullbackLeftPullbackSndIso_hom_fst_assoc]
  simp [Over.pullback]
set_option backward.isDefEq.respectTransparency false in
private theorem twistedProjectionYonedaMap_toPointExtensions (X : SSet.{u}) :
    (twistedProjectionYonedaMap X).left ≫
      (pointedExtensionPullbackIso (rightYonedaLabel X)).hom.left ≫
      pullback.fst (leftJoinExtensionsProjection rightSpacesPoint.{u})
        (rightYonedaLabel X ≫ (simplicialNerveOppositeIso KanCat.{u}).hom) =
      TwistedYoneda.originalToPointExtensions X := by
  unfold twistedProjectionYonedaMap
  rw [Over.comp_left, Category.assoc]
  have h := congrArg Over.Hom.left (pointedExtensionPullbackIso (rightYonedaLabel X)).inv_hom_id
  rw [Over.comp_left, Over.id_left] at h
  rw [← Category.assoc (pointedExtensionPullbackIso (rightYonedaLabel X)).inv.left,
    h, Category.id_comp]
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem twistedYonedaVertexFiberMap_projection {X : SSet.{u}} (x y : X _⦋0⦌) :
    twistedYonedaRightMappingToFiber x y ≫ twistedYonedaVertexFiberMap x y ≫
        pullback.fst (coherentPointedRightUnstraightening (rightYonedaLabel X)).hom
          (twistedYonedaBaseVertex x y) ≫
        (pointedExtensionPullbackIso (rightYonedaLabel X)).hom.left ≫
        pullback.fst (leftJoinExtensionsProjection rightSpacesPoint.{u})
          (rightYonedaLabel X ≫ (simplicialNerveOppositeIso KanCat.{u}).hom) =
      LiftValues.map (rightMappingSpaceToTwistedArrowFiber x y ≫ twistedArrowFiberInclusion x y) ≫
        TwistedYoneda.originalToPointExtensions X := by
  unfold twistedYonedaVertexFiberMap vertexFiberMap
  rw [pullback.lift_fst_assoc]
  simp only [Category.assoc]
  rw [twistedProjectionYonedaMap_toPointExtensions]
  rw [← Category.assoc (twistedYonedaRightMappingToFiber x y)]
  exact congrArg (· ≫ TwistedYoneda.originalToPointExtensions X)
    (twistedYonedaRightMappingToFiber_fst x y)

set_option backward.isDefEq.respectTransparency false in
/-- The full pointwise test reduces to the composites from the original
right mapping spaces, followed by the strict vertex-fiber maps. -/
theorem twistedProjectionYonedaMap_pointwise_of_rightMapping
    (X : SSet.{u}) [X.Quasicategory]
    (h : ∀ x y : X _⦋0⦌, simplicialGeometricWeakEquivalences
      (twistedYonedaRightMappingToFiber x y ≫
        twistedYonedaVertexFiberMap x y)) :
    RightFibrationPointwiseEquivalence (twistedProjectionYonedaMap X) := by
  let f := twistedProjectionYonedaMap X
  let S := (SSet.uliftFunctor.{u + 1,u}).obj (X ⨯ X.op)
  let P := Over.mk (LiftValues.map (twistedArrowProjection X))
  let Q := coherentPointedRightUnstraightening (rightYonedaLabel X)
  let r := coherentPointedRightUnstraighteningIso (rightYonedaLabel X)
  have hp : rightFibrations P.hom := rightFibrations_ulift (rightFibrations_twistedArrowProjection X)
  have hq' : rightFibrations (pullback.snd (SSet.opFunctor.map pointedSpacesProjection)
      (rightYonedaLabel X)) :=
    rightFibrations.pullback_snd _ _
      ((leftFibrations_iff_op_rightFibrations _).1 leftFibrations_pointedSpacesProjection)
  have hq : rightFibrations Q.hom :=
    (rightFibrations.arrow_mk_iso_iff (Arrow.isoMk ((Over.forget S).mapIso r) (Iso.refl _)
      (by simpa using r.hom.w))).2 hq'
  intro v
  obtain ⟨x, y, rfl⟩ := twistedYonedaBaseVertex_surjective v
  let w := twistedYonedaBaseVertex x y
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  let : (pullback P.hom w).KanComplex := kanComplex_pullback_of_rightFibrations _ hp w
  let : (pullback Q.hom w).KanComplex := kanComplex_pullback_of_rightFibrations _ hq w
  let W := simplicialGeometricWeakEquivalences.{u + 1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hW : W (twistedYonedaVertexFiberMap x y) :=
    (W.precomp_iff _ _ (twistedYonedaRightMappingToFiber_geometric x y)).1 (h x y)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hW)

namespace WalkingFiber

open TwistedYoneda
open SimplicialPresheaf.Correspondence (asSCat reverseHomIsInitial)
open NativeCoherentOpposite (opHom)
open RelativeNerve (liftPointJoinIso iso_to_stdSimplex_eq uliftPointSlice_app_right)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)

universe v

/-! The right mapping simplex factors through the walking arrow of its coherent
Hom. Both walking-arrow labels induce isomorphisms on the strict right mapping
spaces by HTT Proposition 2.2.4.1. -/

private abbrev RM := @LeanFormalizations.Quasicategories.rightMappingSpace
private abbrev W (H : SSet.{u}) := SimplicialWalkingArrow.asSCat H
private abbrev s (H : SSet.{u}) := SimplicialWalkingArrow.source H
private abbrev t (H : SSet.{u}) := SimplicialWalkingArrow.target H
private abbrev N := simplicialNerveFunctor.{u}
private abbrev H {D : SmallSimplicialCategory.{u}} (x y : D) := x ⟶[SSet.{u}] y

set_option backward.isDefEq.respectTransparency false in
private def liftedRightMappingIso {X : SSet.{u}} (x y : X _⦋0⦌) :
    LiftValues.obj (RM x y) ≅ RM (X := LiftValues.obj X) (ULift.up x) (ULift.up y) := by
  let a : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let b : (Δ[0] : SSet.{u}) ⟶ X := SSet.const y
  let p := leftJoinExtensionsProjection b
  let e := uliftStdIso.{u, u + 1} ⦋0⦌
  let r := uliftPointOvercategoryIso.{u, u + 1} y
  let a' : (Δ[0] : SSet.{u + 1}) ⟶ LiftValues.obj X := SSet.const (ULift.up x)
  let b' : (Δ[0] : SSet.{u + 1}) ⟶ LiftValues.obj X := SSet.const (ULift.up y)
  have ha : e.hom ≫ a' = LiftValues.map a := by
    change e.hom ≫ (SSet.const (X := Δ[0]) (Y := LiftValues.obj X) (ULift.up x)) = _
    rw [← uliftPoint_diagram_eq]
    exact Iso.hom_inv_id_assoc e _
  let sq : IsPullback (LiftValues.map (pullback.fst p a) ≫ r.hom)
      (LiftValues.map (pullback.snd p a) ≫ e.hom) (leftJoinExtensionsProjection b') a' :=
    ((IsPullback.of_hasPullback p a).map LiftValues).of_iso
    (Iso.refl _) r e (Iso.refl _)
    (Category.id_comp _).symm (Category.id_comp _).symm
    ((Category.comp_id _).trans (uliftPointOvercategoryIso_projection y).symm)
    ((Category.comp_id _).trans ha.symm)
  exact sq.isoPullback

private abbrev walkToModel {D : SmallSimplicialCategory.{u}} (x y : D) :
    W (H x y) ⟶ D := walkingArrowLabel x y (𝟙 (H x y))

private abbrev walkToKan {D : SmallSimplicialCategory.{u}} (x y : D)
    (h : (H x y).KanComplex) :
    EnrichedFunctor SSet.{u} (W (H x y)) KanCat.{u}ᵒᵖ :=
  walkingArrowLabel (op (⟨H x y, h⟩ : KanCat.{u})) (op onePointSpace.{u})
    (MonoidalClosed.unitNatIso.app (H x y)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem walkToModel_isIso {D : SmallSimplicialCategory.{u}} (x y : D) :
    IsIso (HigherToposTheory.rightMappingSpaceMap (N.map (walkToModel x y))
      ((coherentNerveVertexEquiv (W (H x y))).symm (s (H x y)))
      ((coherentNerveVertexEquiv (W (H x y))).symm (t (H x y)))) := by
  let F := walkToModel x y
  let a := (coherentNerveVertexEquiv (W (H x y))).symm (s (H x y))
  let b := (coherentNerveVertexEquiv (W (H x y))).symm (t (H x y))
  let a' := (N.map F).app (op ⦋0⦌) a
  let b' := (N.map F).app (op ⦋0⦌) b
  let h := (coherentNerveRightMappingIso a' b').hom
  rw [← isIso_comp_right_iff _ h]
  change IsIso (HigherToposTheory.rightMappingSpaceMap (N.map F) a b ≫ (coherentNerveRightMappingIso a' b').hom)
  rw [coherentNerveRightMappingIso_naturality]
  let : IsIso (F.map (coherentNerveVertexEquiv _ a) (coherentNerveVertexEquiv _ b)) := by
    dsimp only [a, b]
    rw [Equiv.apply_symm_apply (coherentNerveVertexEquiv (W (H x y))),
      Equiv.apply_symm_apply (coherentNerveVertexEquiv (W (H x y)))]
    change IsIso (𝟙 (H x y))
    infer_instance
  unfold homMap
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem walkToKan_isIso {D : SmallSimplicialCategory.{u}} (x y : D) (h : (H x y).KanComplex) :
    IsIso (HigherToposTheory.rightMappingSpaceMap (liftedSimplicialNerveMap (walkToKan x y h))
      (ULift.up ((coherentNerveVertexEquiv (W (H x y))).symm (s (H x y))))
      (ULift.up ((coherentNerveVertexEquiv (W (H x y))).symm (t (H x y))))) := by
  apply isIso_rightMappingSpaceMap_liftedSimplicialNerveMap
  rw [Equiv.apply_symm_apply (coherentNerveVertexEquiv (W (H x y))),
    Equiv.apply_symm_apply (coherentNerveVertexEquiv (W (H x y)))]
  change IsIso (MonoidalClosed.unitNatIso.app (H x y)).hom
  infer_instance

private theorem transportedMap_congr {A : Type u} {B : Type v}
    [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
    {F G : EnrichedFunctor SSet.{u} A B} (e : F = G) (x y : A) :
    F.map x y ≫ eqToHom (by rw [e]) = G.map x y := by
  subst G
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalCone_ext {n : ℕ} {E : Type v} [EnrichedCategory SSet.{u} E]
    {F G : EnrichedFunctor SSet.{u} (ordinal.{u} (n + 1)) E}
    (h₁ : (coneFace n).comp SSet.{u} F = (coneFace n).comp SSet.{u} G)
    (h₂ : F.obj (coneTip n) = G.obj (coneTip n))
    (h₃ : ∀ i : ordinal.{u} n,
      F.map ((coneFace n).obj i) (coneTip n) ≫ eqToHom (by
        have h := congrArg (fun K : EnrichedFunctor SSet.{u} (ordinal.{u} n) E ↦ K.obj i) h₁
        change F.obj ((coneFace n).obj i) = G.obj ((coneFace n).obj i) at h
        rw [h, h₂]) = G.map ((coneFace n).obj i) (coneTip n)) : F = G := by
  let P := (coneEvaluation n).comp SSet.{u} F
  let Q := (coneEvaluation n).comp SSet.{u} G
  let h (x : asSCat (conePresheaf.{u} n)) : P.obj x = Q.obj x := match x with
    | .some i => congrArg (fun K : EnrichedFunctor SSet.{u} (ordinal.{u} n) E ↦ K.obj i) h₁
    | .none => h₂
  have he : P = Q := by
    refine EnrichedFunctor.ext SSet.{u} h ?_
    intro i j
    cases i <;> cases j
    case none.none =>
      change (eId SSet.{u} (coneTip n) ≫ F.map (coneTip n) (coneTip n)) ≫ eqToHom _ =
        eId SSet.{u} (coneTip n) ≫ G.map (coneTip n) (coneTip n)
      rw [F.map_id, G.map_id]
      have hId {a b : E} (h : a = b) :
          eId SSet.{u} a ≫ eqToHom (by rw [h]) = eId SSet.{u} b := by
        subst b
        exact Category.comp_id _
      exact hId h₂
    case none.some i => exact (reverseHomIsInitial (conePresheaf n) i).hom_ext _ _
    case some.none i =>
      change (𝟙 _ ≫ F.map ((coneFace n).obj i) (coneTip n)) ≫ eqToHom _ =
        𝟙 _ ≫ G.map ((coneFace n).obj i) (coneTip n)
      rw [Category.id_comp, Category.id_comp]
      exact h₃ i
    case some.some i j => exact transportedMap_congr h₁ i j
  have hg := congrArg (fun T ↦ (coneEvaluationIso n).inv.comp SSet.{u} T) he
  change (coneEvaluationIso n).inv.comp SSet.{u} ((coneEvaluation n).comp SSet.{u} F) =
    (coneEvaluationIso n).inv.comp SSet.{u} ((coneEvaluation n).comp SSet.{u} G) at hg
  simp only [← EnrichedFunctor.comp_assoc] at hg
  change ((coneEvaluationIso n).inv ≫ (coneEvaluationIso n).hom).comp SSet.{u} F =
    ((coneEvaluationIso n).inv ≫ (coneEvaluationIso n).hom).comp SSet.{u} G at hg
  rw [Iso.inv_hom_id] at hg
  have hCompose (T : EnrichedFunctor SSet.{u} (ordinal.{u} (n + 1)) E) :
      (𝟙 (ordinal.{u} (n + 1))).comp SSet.{u} T = T := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
    intro a b
    exact (congrArg (· ≫ 𝟙 _) (Category.id_comp (T.map a b))).trans (Category.comp_id _)
  exact (hCompose F).symm.trans (hg.trans (hCompose G))

private abbrev constantFrom (A B : SmallSimplicialCategory.{u}) (b : B) : A ⟶ B :=
  EnrichedOver.constant SSet.{u} A (show ForgetEnrichment SSet.{u} B from b)

private theorem eq_constantFrom {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B) (b : B)
    (h : ∀ x, F.obj x = b) (ht : IsTerminal (b ⟶[SSet.{u}] b)) :
    F = constantFrom A B b :=
  EnrichedFunctor.ext SSet.{u} h (fun _ _ ↦ ht.hom_ext _ _)

private theorem targetFace_collapse_constant (n : ℕ) :
    targetFace.{u} n ≫ opHom (collapseTargetFunctor n) =
      constantFrom (ordinal n) (EnrichedOp (ordinal (n + 1))) (op (coneTip n)) := by
  apply eq_constantFrom _ _ targetFace_collapse_obj
  change IsTerminal (coneTip n ⟶[SSet.{u}] coneTip n)
  let t := coneTip.{u} n
  letI : IsIso (eId SSet.{u} t) := SimplicialThickening.isIso_eId t
  exact CartesianMonoidalCategory.isTerminalTensorUnit.ofIso (asIso (eId SSet.{u} t))

private theorem constantFrom_comp {A B C : SmallSimplicialCategory.{u}}
    (b : B) (F : B ⟶ C) :
    constantFrom A B b ≫ F = constantFrom A C (F.obj b) :=
  EnrichedOver.constant_comp (C := ForgetEnrichment SSet.{u} B)
    (B := ForgetEnrichment SSet.{u} C) SSet.{u} (ForgetEnrichment SSet.{u} A) b F

set_option backward.isDefEq.respectTransparency false in
private theorem pair_constantFrom {A B C : SmallSimplicialCategory.{u}}
    (b : B) (c : C) :
    SimplicialCategoryProduct.pair (constantFrom A B b) (constantFrom A C c) =
      constantFrom A (SimplicialCategoryProduct.obj B C) (b, c) := by
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit B C)
  · change _ ≫ SimplicialCategoryProduct.π₁ B C = _ ≫ SimplicialCategoryProduct.π₁ B C
    rw [SimplicialCategoryProduct.pair_π₁, constantFrom_comp]
    rfl
  · change _ ≫ SimplicialCategoryProduct.π₂ B C = _ ≫ SimplicialCategoryProduct.π₂ B C
    rw [SimplicialCategoryProduct.pair_π₂, constantFrom_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem projectedBlocks_walk {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (x y : D) (F : ordinal.{u} (n + 1) ⟶ W (H x y))
    (h₀ : coneFace n ≫ F = constantFrom (ordinal n) (W (H x y)) (s (H x y)))
    (h₁ : F.obj (coneTip n) = t (H x y)) :
    projectedBlocks (collapseTargetFunctor n ≫ F ≫ walkToModel x y) =
      constantFrom (ordinal.{u} n) (product D) (x, op y) := by
  have hh₀ : sourceFace n ≫ collapseTargetFunctor n ≫ F ≫ walkToModel x y =
      constantFrom (ordinal.{u} n) D x := by
    rw [← Category.assoc (sourceFace n), sourceFace_collapse,
      ← Category.assoc (coneFace n), h₀, constantFrom_comp]
    rfl
  have hh₁ : targetFace n ≫ opHom (collapseTargetFunctor n ≫ F ≫ walkToModel x y) =
      constantFrom (ordinal.{u} n) (EnrichedOp D) (op y) := by
    let O := NativeCoherentOpposite.enrichedOp.{u}
    change targetFace n ≫ O.map (collapseTargetFunctor n ≫ F ≫ walkToModel x y) = _
    rw [Functor.map_comp, ← Category.assoc]
    change (targetFace n ≫ opHom (collapseTargetFunctor n)) ≫ opHom (F ≫ walkToModel x y) = _
    rw [targetFace_collapse_constant, constantFrom_comp]
    change constantFrom (ordinal n) (EnrichedOp D)
      (op ((walkToModel x y).obj (F.obj (coneTip n)))) = _
    rw [h₁]
    rfl
  change SimplicialCategoryProduct.pair
    (sourceFace n ≫ collapseTargetFunctor n ≫ F ≫ walkToModel x y)
    (targetFace n ≫ opHom (collapseTargetFunctor n ≫ F ≫ walkToModel x y)) = _
  rw [hh₀, hh₁, pair_constantFrom]

private abbrev pointedOldLabel {D : SmallSimplicialCategory.{u}}
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) := twistedHomLabel hD

set_option backward.isDefEq.respectTransparency false in
private theorem kanConeSimplex_walk_face {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) (x y : D)
    (F : ordinal.{u} (n + 1) ⟶ W (H x y))
    (h₀ : coneFace n ≫ F = constantFrom (ordinal n) (W (H x y)) (s (H x y)))
    (h₁ : F.obj (coneTip n) = t (H x y)) :
    (coneFace n).comp SSet.{u} (kanConeSimplex hD (collapseTargetFunctor n ≫ F ≫ walkToModel x y)) =
      (coneFace n).comp SSet.{u} (F.comp SSet.{u} (walkToKan x y (hD x y))) := by
  rw [kanConeSimplex_face, projectedBlocks_walk x y F h₀ h₁, ← EnrichedFunctor.comp_assoc]
  change (constantFrom _ _ (x, op y)).comp SSet.{u} (pointedOldLabel hD) =
    (coneFace n ≫ F).comp SSet.{u} (walkToKan x y (hD x y))
  rw [h₀]
  rw [EnrichedOver.constant_comp, EnrichedOver.constant_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem kanConeSimplex_mixed {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (F : ordinal.{u} (n + n + 1) ⟶ D) (i : ordinal.{u} n) :
    (kanConeSimplex hD F).map ((coneFace n).obj i) (coneTip n) ≫
      eqToHom (by
        have h := kanConeSimplex_evaluation hD F
        exact congrArg (fun k : EnrichedFunctor SSet.{u} (asSCat (conePresheaf n)) KanCat.{u}ᵒᵖ ↦
          k.obj (some i) ⟶[SSet.{u}] k.obj none) h) =
      mixedMap hD F i ≫ (MonoidalClosed.unitNatIso.app
        ((homPresheaf D hD).value ((projectedBlocks F).obj i))).hom := by
  have h := transportedMap_congr (kanConeSimplex_evaluation hD F) (some i) none
  change (𝟙 _ ≫ (kanConeSimplex hD F).map ((coneFace n).obj i) (coneTip n)) ≫ eqToHom _ =
    mixedMap hD F i ≫ (MonoidalClosed.unitNatIso.app _).hom at h
  rw [Category.id_comp] at h
  exact h

private theorem kanConeSimplex_walk_tip {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) (x y : D)
    (F : ordinal.{u} (n + 1) ⟶ W (H x y))
    (h₁ : F.obj (coneTip n) = t (H x y)) :
    (kanConeSimplex hD (collapseTargetFunctor n ≫ F ≫ walkToModel x y)).obj (coneTip n) =
      (F.comp SSet.{u} (walkToKan x y (hD x y))).obj (coneTip n) := by
  rw [kanConeSimplex_tip]
  change _ = (walkToKan x y (hD x y)).obj (F.obj (coneTip n))
  rw [h₁]
  rfl

private theorem comp_map_transport {A B : Type u} {C : Type v}
    [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B] [EnrichedCategory SSet.{u} C]
    (F : EnrichedFunctor SSet.{u} A B) (G : EnrichedFunctor SSet.{u} B C)
    {i j : A} {a b : B} (ha : F.obj i = a) (hb : F.obj j = b) :
    (F.comp SSet.{u} G).map i j ≫
      eqToHom (by change (G.obj (F.obj i) ⟶[SSet.{u}] G.obj (F.obj j)) = _
                  rw [ha, hb]) =
      (F.map i j ≫ eqToHom (by rw [ha, hb])) ≫ G.map a b := by
  subst a b
  simp only [eqToHom_refl, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem mixedMap_walk {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) (x y : D)
    (F : ordinal.{u} (n + 1) ⟶ W (H x y)) (i : ordinal.{u} n)
    (h₀ : F.obj ((coneFace n).obj i) = s (H x y)) (h₁ : F.obj (coneTip n) = t (H x y)) :
    mixedMap hD (collapseTargetFunctor n ≫ F ≫ walkToModel x y) i ≫
      (eqToHom (by
        rw [mixedValue_collapse]
        change ((walkToModel x y).obj (F.obj ((coneFace n).obj i)) ⟶[SSet.{u}]
          (walkToModel x y).obj (F.obj (coneTip n))) = _
        rw [h₀, h₁]
        rfl) : _ ⟶ H x y) =
    F.map ((coneFace n).obj i) (coneTip n) ≫ eqToHom (by rw [h₀, h₁]; rfl) := by
  let G := F ≫ walkToModel x y
  have h : (G.obj ((coneFace n).obj i) ⟶[SSet.{u}] G.obj (coneTip n)) = H x y := by
    change ((walkToModel x y).obj (F.obj ((coneFace n).obj i)) ⟶[SSet.{u}]
      (walkToModel x y).obj (F.obj (coneTip n))) = _
    rw [h₀, h₁]
    rfl
  rw [← eqToHom_trans (mixedValue_collapse hD G i) h, ← Category.assoc, mixedMap_collapse]
  change (F.comp SSet.{u} (walkToModel x y)).map _ _ ≫ eqToHom _ = _
  rw [comp_map_transport F (walkToModel x y) h₀ h₁]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private theorem kanConeSimplex_walk_mixed {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) (x y : D)
    (F : ordinal.{u} (n + 1) ⟶ W (H x y)) (i : ordinal.{u} n)
    (h₀ : coneFace n ≫ F = constantFrom (ordinal n) (W (H x y)) (s (H x y)))
    (h₁ : F.obj (coneTip n) = t (H x y)) :
    (kanConeSimplex hD (collapseTargetFunctor n ≫ F ≫ walkToModel x y)).map
        ((coneFace n).obj i) (coneTip n) ≫
      eqToHom (by
        have h := congrArg (fun T : EnrichedFunctor SSet.{u} (ordinal.{u} n) KanCat.{u}ᵒᵖ ↦
          T.obj i) (kanConeSimplex_walk_face hD x y F h₀ h₁)
        change (kanConeSimplex hD (collapseTargetFunctor n ≫ F ≫ walkToModel x y)).obj
          ((coneFace n).obj i) = _ at h
        rw [h, kanConeSimplex_walk_tip hD x y F h₁]
        rfl) =
    (F.comp SSet.{u} (walkToKan x y (hD x y))).map ((coneFace n).obj i) (coneTip n) := by
  let G := collapseTargetFunctor n ≫ F ≫ walkToModel x y
  let K := walkToKan x y (hD x y)
  have hs : F.obj ((coneFace n).obj i) = s (H x y) :=
    congrArg (fun T : ordinal.{u} n ⟶ W (H x y) ↦ T.obj i) h₀
  have he : (homPresheaf D hD).value ((projectedBlocks G).obj i) = H x y := by
    rw [projectedBlocks_walk x y F h₀ h₁]
    rfl
  let P := (homPresheaf D hD).value ((projectedBlocks G).obj i)
  let U := MonoidalClosed.unitNatIso (C := SSet.{u})
  let z := (F.map ((coneFace n).obj i) (coneTip n) ≫
    eqToHom (by rw [hs, h₁]; rfl) : (conePresheaf n).value i ⟶ H x y)
  have hNatur :
      (U.app P).hom ≫ eqToHom (congrArg (fun T ↦ (ihom (𝟙_ SSet.{u})).obj T) he) =
        eqToHom he ≫ (U.app (H x y)).hom := by
    have h := U.hom.naturality (eqToHom he)
    change eqToHom he ≫ (U.app (H x y)).hom =
      (U.app P).hom ≫ (ihom (𝟙_ SSet.{u})).map (eqToHom he) at h
    exact (congrArg ((U.app P).hom ≫ ·) (eqToHom_map (ihom (𝟙_ SSet.{u})) he).symm).trans h.symm
  have hE : ((kanConeSimplex hD G).obj ((coneFace n).obj i) ⟶[SSet.{u}]
      (kanConeSimplex hD G).obj (coneTip n)) = (ihom (𝟙_ SSet.{u})).obj P :=
    congrArg (fun k : EnrichedFunctor SSet.{u} (asSCat (conePresheaf n)) KanCat.{u}ᵒᵖ ↦
      k.obj (some i) ⟶[SSet.{u}] k.obj none) (kanConeSimplex_evaluation hD G)
  have hMixed := kanConeSimplex_mixed hD G i
  have hLeft : (kanConeSimplex hD G).map ((coneFace n).obj i) (coneTip n) ≫
      eqToHom (hE.trans (congrArg (fun T ↦ (ihom (𝟙_ SSet.{u})).obj T) he)) =
      z ≫ (U.app (H x y)).hom := by
    rw [← eqToHom_trans hE (congrArg (fun T ↦ (ihom (𝟙_ SSet.{u})).obj T) he),
      ← Category.assoc, hMixed, Category.assoc]
    change mixedMap hD G i ≫ (U.app P).hom ≫ _ = _
    rw [hNatur, ← Category.assoc, mixedMap_walk hD x y F i hs h₁]
  let m := (F.comp SSet.{u} K).map ((coneFace n).obj i) (coneTip n)
  have hK : ((F.comp SSet.{u} K).obj ((coneFace n).obj i) ⟶[SSet.{u}]
      (F.comp SSet.{u} K).obj (coneTip n)) = (ihom (𝟙_ SSet.{u})).obj (H x y) := by
    change (K.obj (F.obj ((coneFace n).obj i)) ⟶[SSet.{u}] K.obj (F.obj (coneTip n))) = _
    rw [hs, h₁]
    rfl
  have hm : m ≫ eqToHom hK = z ≫ (U.app (H x y)).hom :=
    comp_map_transport F K hs h₁
  apply (cancel_mono (eqToHom hK)).mp
  rw [Category.assoc, eqToHom_trans]
  exact hLeft.trans hm.symm

-- Equality of the two descriptions of the full cone, using its face, tip,
-- and mixed Homs.
private theorem kanConeSimplex_walk {D : SmallSimplicialCategory.{u}} {n : ℕ}
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) (x y : D)
    (F : ordinal.{u} (n + 1) ⟶ W (H x y))
    (h₀ : coneFace n ≫ F = constantFrom (ordinal n) (W (H x y)) (s (H x y)))
    (h₁ : F.obj (coneTip n) = t (H x y)) :
    kanConeSimplex hD (collapseTargetFunctor n ≫ F ≫ walkToModel x y) =
      F.comp SSet.{u} (walkToKan x y (hD x y)) :=
  ordinalCone_ext (kanConeSimplex_walk_face hD x y F h₀ h₁) (kanConeSimplex_walk_tip hD x y F h₁)
    (fun i ↦ kanConeSimplex_walk_mixed hD x y F i h₀ h₁)

local notation "sharedJoin" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "sharedJoinInl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "sharedJoinInr" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "sharedJoinStdIso" => LeanFormalizations.Quasicategories.simplicialJoinStdIso
local notation "RMHom" => LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv

-- Evaluation in the strict join model of a right mapping space.
private abbrev joinEval {X : SSet.{u}} (x y : X _⦋0⦌) {n : ℕ}
    (a : (RM x y).obj (op ⦋n⦌)) : sharedJoin (Δ[n] : SSet.{u}) Δ[0] ⟶ X :=
  (RMHom (Δ[n] : SSet.{u}) x y (SSet.yonedaEquiv.symm a)).val

set_option backward.isDefEq.respectTransparency false in
private theorem joinEval_app {X : SSet.{u}} (x y : X _⦋0⦌) {n : ℕ}
    (a : (RM x y).obj (op ⦋n⦌)) :
    joinEval x y a = ((rightMappingFreeFace x y).app (op ⦋n⦌) a).right := by
  let p := Under.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)
  let e := (simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv Δ[n] p
  let f := SSet.yonedaEquiv.symm a ≫ rightMappingFreeFace x y
  let J := e.symm f
  change J.right = _
  have h := simplicialJoinUnderRight_homEquiv_app_right J (op ⦋n⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  change ((e (e.symm f)).app _ _).right = _ at h
  rw [e.apply_symm_apply, Equiv.symm_apply_apply] at h
  have hId : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
    𝟙 (sharedJoin (Δ[n] : SSet.{u}) Δ[0]) := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _
  rw [hId, Category.id_comp] at h
  change ((SSet.yonedaEquiv.symm a ≫ rightMappingFreeFace x y).app _ (SSet.yonedaEquiv (𝟙 _))).right = _ at h
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  exact h.symm

private theorem joinEval_vertex {X : SSet.{u}} (x y : X _⦋0⦌) {n : ℕ}
    (a : (RM x y).obj (op ⦋n⦌)) :
    sharedJoinInl _ _ ≫ joinEval x y a = SSet.const x :=
  (RMHom (Δ[n] : SSet.{u}) x y (SSet.yonedaEquiv.symm a)).property.1

private theorem joinEval_tip {X : SSet.{u}} (x y : X _⦋0⦌) {n : ℕ}
    (a : (RM x y).obj (op ⦋n⦌)) :
    sharedJoinInr _ _ ≫ joinEval x y a = SSet.const y :=
  (RMHom (Δ[n] : SSet.{u}) x y (SSet.yonedaEquiv.symm a)).property.2

private abbrev realizedJoinEval {D : SmallSimplicialCategory.{u}}
    (x y : (N.obj D) _⦋0⦌) {n : ℕ} (a : (RM x y).obj (op ⦋n⦌)) :
    ordinal.{u} (n + 1) ⟶ D :=
  SSet.yonedaEquiv ((sharedJoinStdIso n 0).inv ≫ joinEval x y a)

set_option backward.isDefEq.respectTransparency false in
private theorem realizedJoinEval_face {D : SmallSimplicialCategory.{u}}
    (x y : (N.obj D) _⦋0⦌) {n : ℕ} (a : (RM x y).obj (op ⦋n⦌)) :
    coneFace n ≫ realizedJoinEval x y a =
      constantFrom (ordinal.{u} n) D (coherentNerveVertexEquiv D x) := by
  change (N.obj D).map (inl' ⦋n⦌ ⦋0⦌).op
    (SSet.yonedaEquiv ((sharedJoinStdIso n 0).inv ≫ joinEval x y a)) = _
  rw [SSet.yonedaEquiv_naturality, ← Category.assoc,
    ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
    Category.assoc (sharedJoinInl _ _), Iso.hom_inv_id, Category.comp_id, joinEval_vertex]
  have h : (SSet.const x : (Δ[n] : SSet.{u}) ⟶ N.obj D) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm x := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [h, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
  let f := cosimplicialThickening.{u}.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
  let x₀ := x.obj ⟨⟨0⟩⟩
  have hx : constantFrom (ordinal 0) D x₀ = x :=
    enrichedFunctor_pointThickening_eq_constant (C := ForgetEnrichment SSet.{u} D) x
  change f ≫ x = constantFrom (ordinal n) D x₀
  refine (congrArg (f ≫ ·) hx.symm).trans ?_
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro i j
  change (f.map i j ≫ CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x₀) ≫ 𝟙 _ =
    CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x₀
  rw [Category.comp_id, ← Category.assoc, CartesianMonoidalCategory.comp_toUnit]

set_option backward.isDefEq.respectTransparency false in
private theorem realizedJoinEval_tip {D : SmallSimplicialCategory.{u}}
    (x y : (N.obj D) _⦋0⦌) {n : ℕ} (a : (RM x y).obj (op ⦋n⦌)) :
    (realizedJoinEval x y a).obj (coneTip n) = coherentNerveVertexEquiv D y := by
  have h : (cosimplicialThickening.{u}.map (inr' ⦋n⦌ ⦋0⦌) ≫ realizedJoinEval x y a) = y := by
    change (N.obj D).map (inr' ⦋n⦌ ⦋0⦌).op
      (SSet.yonedaEquiv ((sharedJoinStdIso n 0).inv ≫ joinEval x y a)) = y
    rw [SSet.yonedaEquiv_naturality, ← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
      Category.assoc (sharedJoinInr _ _), Iso.hom_inv_id, Category.comp_id, joinEval_tip, ← SSet.yonedaEquiv_symm_zero,
      Equiv.apply_symm_apply]
  rw [coherentNerveVertexEquiv_eval]
  exact congrArg (fun F : ordinal.{u} 0 ⟶ D ↦ F.obj ⟨⟨0⟩⟩) h

set_option backward.isDefEq.respectTransparency false in
private theorem joinEval_map {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) {n : ℕ}
    (a : (RM x y).obj (op ⦋n⦌)) :
    joinEval (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
      ((LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y).app (op ⦋n⦌) a) =
        joinEval x y a ≫ f := by
  unfold joinEval
  have h := LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv f x y
    (SSet.yonedaEquiv.symm a)
  rw [← SSet.yonedaEquiv_symm_comp]
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem realizedJoinEval_map {A D : SmallSimplicialCategory.{u}}
    (G : A ⟶ D) (x y : (N.obj A) _⦋0⦌) {n : ℕ} (a : (RM x y).obj (op ⦋n⦌)) :
    realizedJoinEval ((N.map G).app (op ⦋0⦌) x) ((N.map G).app (op ⦋0⦌) y)
      ((LeanFormalizations.Quasicategories.rightMappingSpaceMap (N.map G) x y).app (op ⦋n⦌) a) =
        realizedJoinEval x y a ≫ G := by
  unfold realizedJoinEval
  rw [joinEval_map, ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedRightMappingIso_fst {X : SSet.{u}} (x y : X _⦋0⦌) :
    (liftedRightMappingIso x y).hom ≫
        rightMappingFreeFace (X := LiftValues.obj X) (ULift.up x) (ULift.up y) =
      LiftValues.map (rightMappingFreeFace x y) ≫ (uliftPointOvercategoryIso.{u, u + 1} y).hom := by
  unfold liftedRightMappingIso
  exact IsPullback.isoPullback_hom_fst _

set_option backward.isDefEq.respectTransparency false in
private theorem joinEval_lift {X : SSet.{u}} (x y : X _⦋0⦌) {n : ℕ}
    (a : (RM x y).obj (op ⦋n⦌)) :
    joinEval (X := LiftValues.obj X) (ULift.up x) (ULift.up y)
      ((liftedRightMappingIso x y).hom.app (op ⦋n⦌) (ULift.up a)) =
        (liftPointJoinIso n).inv ≫ LiftValues.map (joinEval x y a) := by
  rw [joinEval_app, joinEval_app]
  let d := op ⦋n⦌
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (liftedRightMappingIso_fst x y) d)
    (ULift.up a : (LiftValues.obj (RM x y)).obj d)
  change (rightMappingFreeFace (X := LiftValues.obj X) (ULift.up x) (ULift.up y)).app d
      ((liftedRightMappingIso x y).hom.app d (ULift.up a)) =
    (uliftPointOvercategoryIso.{u, u + 1} y).hom.app d (ULift.up ((rightMappingFreeFace x y).app d a)) at h
  exact (congrArg Under.Hom.right h).trans (uliftPointSlice_app_right y ((rightMappingFreeFace x y).app d a))

private theorem joinEval_std {D : SmallSimplicialCategory.{u}} (x y : (N.obj D) _⦋0⦌)
    {n : ℕ} (a : (RM x y).obj (op ⦋n⦌)) :
    joinEval x y a = (sharedJoinStdIso n 0).hom ≫ SSet.yonedaEquiv.symm
      (realizedJoinEval x y a) := by
  unfold realizedJoinEval
  rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem liftStdSimplex_join {n : ℕ} :
    (liftPointJoinIso.{u} n).inv ≫ LiftValues.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 0).hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} n 0).hom ≫ (uliftStdIso.{u, u + 1} ⦋n + 1⦌).inv := by
  have h : (liftPointJoinIso n).hom ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} n 0).hom =
      LiftValues.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 0).hom ≫ (uliftStdIso.{u, u + 1} ⦋n + 1⦌).hom :=
    congrArg Iso.hom (iso_to_stdSimplex_eq
      (liftPointJoinIso.{u} n ≪≫ LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} n 0)
      (LiftValues.mapIso (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 0) ≪≫
        uliftStdIso.{u, u + 1} ⦋n + 1⦌))
  apply (cancel_mono (uliftStdIso.{u, u + 1} ⦋n + 1⦌).hom).mp
  rw [Category.assoc, ← h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem joinEval_lifted_map {A : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} A KanCat.{u}ᵒᵖ) (x y : (N.obj A) _⦋0⦌)
    {n : ℕ} (a : (RM x y).obj (op ⦋n⦌)) :
    let g := liftedSimplicialNerveMap F
    joinEval (g.app (op ⦋0⦌) (ULift.up x)) (g.app (op ⦋0⦌) (ULift.up y))
      ((LeanFormalizations.Quasicategories.rightMappingSpaceMap g (ULift.up x) (ULift.up y)).app
        (op ⦋n⦌) ((liftedRightMappingIso x y).hom.app (op ⦋n⦌) (ULift.up a))) =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} n 0).hom ≫ SSet.yonedaEquiv.symm
          ((realizedJoinEval x y a).comp SSet.{u} F) := by
  dsimp only
  rw [joinEval_map, joinEval_lift, joinEval_std, Functor.map_comp,
    ← Category.assoc (liftPointJoinIso n).inv, liftStdSimplex_join]
  simp only [Category.assoc]
  apply congrArg ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} n 0).hom ≫ ·)
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let G := realizedJoinEval x y a
  let g : (Δ[n + 1] : SSet.{u}) ⟶ N.obj A := SSet.yonedaEquiv.symm G
  have h : SSet.yonedaEquiv ((uliftStdIso.{u, u + 1} ⦋n + 1⦌).inv ≫ LiftValues.map g) =
      (ULift.up G : (LiftValues.obj (N.obj A)) _⦋n + 1⦌) := by
    change ULift.up (SSet.yonedaEquiv g) = ULift.up G
    exact congrArg ULift.up (Equiv.apply_symm_apply _ _)
  rw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sharedMap_isIso {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌)
    [IsIso (HigherToposTheory.rightMappingSpaceMap f x y)] :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) := by
  rw [← isIso_comp_left_iff (rightMappingSpaceIso x y).hom,
    ← rightMappingSpaceIso_naturality]
  infer_instance

private abbrev wSrc {D : SmallSimplicialCategory.{u}} (x y : D) :
    (N.obj (W (H x y))) _⦋0⦌ := (coherentNerveVertexEquiv _).symm (s (H x y))

private abbrev wTgt {D : SmallSimplicialCategory.{u}} (x y : D) :
    (N.obj (W (H x y))) _⦋0⦌ := (coherentNerveVertexEquiv _).symm (t (H x y))

private abbrev modelSrc {D : SmallSimplicialCategory.{u}} (x y : D) :=
  (N.map (walkToModel x y)).app (op ⦋0⦌) (wSrc x y)

private abbrev modelTgt {D : SmallSimplicialCategory.{u}} (x y : D) :=
  (N.map (walkToModel x y)).app (op ⦋0⦌) (wTgt x y)

private abbrev kanSrc {D : SmallSimplicialCategory.{u}} (x y : D) (h : (H x y).KanComplex) :=
  (liftedSimplicialNerveMap (walkToKan x y h)).app (op ⦋0⦌) (ULift.up (wSrc x y))

private abbrev kanTgt {D : SmallSimplicialCategory.{u}} (x y : D) (h : (H x y).KanComplex) :=
  (liftedSimplicialNerveMap (walkToKan x y h)).app (op ⦋0⦌) (ULift.up (wTgt x y))

set_option backward.isDefEq.respectTransparency false in
private theorem modelSrc_obj {D : SmallSimplicialCategory.{u}} (x y : D) :
    coherentNerveVertexEquiv D (modelSrc x y) = x := by
  rw [coherentNerveVertexEquiv_naturality]
  change (walkToModel x y).obj ((coherentNerveVertexEquiv _)
    ((coherentNerveVertexEquiv _).symm (s (H x y)))) = _
  exact congrArg (walkToModel x y).obj ((coherentNerveVertexEquiv _).apply_symm_apply _)

set_option backward.isDefEq.respectTransparency false in
private theorem modelTgt_obj {D : SmallSimplicialCategory.{u}} (x y : D) :
    coherentNerveVertexEquiv D (modelTgt x y) = y := by
  rw [coherentNerveVertexEquiv_naturality]
  change (walkToModel x y).obj ((coherentNerveVertexEquiv _)
    ((coherentNerveVertexEquiv _).symm (t (H x y)))) = _
  exact congrArg (walkToModel x y).obj ((coherentNerveVertexEquiv _).apply_symm_apply _)

set_option backward.isDefEq.respectTransparency false in
private theorem kanSrc_obj {D : SmallSimplicialCategory.{u}} (x y : D) (h : (H x y).KanComplex) :
    simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ) (kanSrc x y h) =
      op (⟨H x y, h⟩ : KanCat.{u}) := by
  change (walkToKan x y h).obj ((wSrc x y).obj ⟨⟨0⟩⟩) = _
  rw [← coherentNerveVertexEquiv_eval]
  exact congrArg (walkToKan x y h).obj ((coherentNerveVertexEquiv _).apply_symm_apply _)

set_option backward.isDefEq.respectTransparency false in
private theorem kanTgt_obj {D : SmallSimplicialCategory.{u}} (x y : D) (h : (H x y).KanComplex) :
    simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ) (kanTgt x y h) = op onePointSpace.{u} := by
  change (walkToKan x y h).obj ((wTgt x y).obj ⟨⟨0⟩⟩) = _
  rw [← coherentNerveVertexEquiv_eval]
  exact congrArg (walkToKan x y h).obj ((coherentNerveVertexEquiv _).apply_symm_apply _)

private def walkToModelIso {D : SmallSimplicialCategory.{u}} (x y : D) :
    RM (wSrc x y) (wTgt x y) ≅ RM (modelSrc x y) (modelTgt x y) := by
  letI := walkToModel_isIso x y
  letI := sharedMap_isIso (N.map (walkToModel x y)) (wSrc x y) (wTgt x y)
  exact asIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap (N.map (walkToModel x y))
    (wSrc x y) (wTgt x y))

private def walkToKanIso {D : SmallSimplicialCategory.{u}} (x y : D) (h : (H x y).KanComplex) :
    LiftValues.obj (RM (wSrc x y) (wTgt x y)) ≅ RM (kanSrc x y h) (kanTgt x y h) := by
  letI := walkToKan_isIso x y h
  letI := sharedMap_isIso (liftedSimplicialNerveMap (walkToKan x y h))
    (ULift.up (wSrc x y)) (ULift.up (wTgt x y))
  exact liftedRightMappingIso (wSrc x y) (wTgt x y) ≪≫
    asIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      (liftedSimplicialNerveMap (walkToKan x y h)) (ULift.up (wSrc x y)) (ULift.up (wTgt x y)))

private theorem joinEval_rebase {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    (hx : x = x') (hy : y = y') {n : ℕ} (a : (RM x y).obj (op ⦋n⦌)) :
    joinEval x' y' ((eqToHom (by rw [hx, hy]) : RM x y ⟶ RM x' y').app (op ⦋n⦌) a) =
      joinEval x y a := by
  subst x' y'
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rightMappingConeModel_eq {X : SSet.{u}} (x y : X _⦋0⦌) {n : ℕ}
    (a : (RM x y).obj (op ⦋n⦌)) :
    rightMappingConeModel x y a =
    realizedJoinEval ((topUnit X).app (op ⦋0⦌) x) ((topUnit X).app (op ⦋0⦌) y)
      ((LeanFormalizations.Quasicategories.rightMappingSpaceMap (topUnit X) x y).app (op ⦋n⦌) a) := by
  unfold realizedJoinEval
  rw [joinEval_map, ← Category.assoc, SSet.yonedaEquiv_comp, joinEval_app]
  rfl

private abbrev modelSrc_eq_topUnit {X : SSet.{u}} (x y : X _⦋0⦌) :
    modelSrc (yonedaModelVertex x) (yonedaModelVertex y) = (topUnit X).app (op ⦋0⦌) x :=
  (coherentNerveVertexEquiv _).injective (modelSrc_obj _ _)

private abbrev modelTgt_eq_topUnit {X : SSet.{u}} (x y : X _⦋0⦌) :
    modelTgt (yonedaModelVertex x) (yonedaModelVertex y) = (topUnit X).app (op ⦋0⦌) y :=
  (coherentNerveVertexEquiv _).injective (modelTgt_obj _ _)

private def walkToPresentationIso {X : SSet.{u}} (x y : X _⦋0⦌) :
    RM (wSrc (yonedaModelVertex x) (yonedaModelVertex y))
      (wTgt (yonedaModelVertex x) (yonedaModelVertex y)) ≅
    RM ((topUnit X).app (op ⦋0⦌) x) ((topUnit X).app (op ⦋0⦌) y) :=
  walkToModelIso (yonedaModelVertex x) (yonedaModelVertex y) ≪≫
    eqToIso (by rw [modelSrc_eq_topUnit x y, modelTgt_eq_topUnit x y])

private abbrev rmToWalk {X : SSet.{u}} (x y : X _⦋0⦌) :
    RM x y ⟶ RM (wSrc (yonedaModelVertex x) (yonedaModelVertex y))
      (wTgt (yonedaModelVertex x) (yonedaModelVertex y)) :=
  LeanFormalizations.Quasicategories.rightMappingSpaceMap (topUnit X) x y ≫
    (walkToPresentationIso x y).inv

set_option backward.isDefEq.respectTransparency false in
private theorem rightMappingConeModel_walk {X : SSet.{u}} (x y : X _⦋0⦌) {n : ℕ}
    (a : (RM x y).obj (op ⦋n⦌)) :
    rightMappingConeModel x y a =
      realizedJoinEval _ _ ((rmToWalk x y).app (op ⦋n⦌) a) ≫
        walkToModel (yonedaModelVertex x) (yonedaModelVertex y) := by
  let d := op ⦋n⦌
  let G := walkToModel (yonedaModelVertex x) (yonedaModelVertex y)
  let j := walkToPresentationIso x y
  let b := (rmToWalk x y).app d a
  have hb : j.hom.app d b =
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (topUnit X) x y).app d a := by
    change ((LeanFormalizations.Quasicategories.rightMappingSpaceMap (topUnit X) x y ≫
      j.inv).app d a |> j.hom.app d) = _
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [rightMappingConeModel_eq, ← hb]
  change realizedJoinEval _ _ (j.hom.app d b) = realizedJoinEval _ _ b ≫ G
  change realizedJoinEval _ _ ((eqToHom (by rw [modelSrc_eq_topUnit x y, modelTgt_eq_topUnit x y]) :
      RM (modelSrc (yonedaModelVertex x) (yonedaModelVertex y))
        (modelTgt (yonedaModelVertex x) (yonedaModelVertex y)) ⟶
        RM ((topUnit X).app (op ⦋0⦌) x) ((topUnit X).app (op ⦋0⦌) y)).app d
      ((LeanFormalizations.Quasicategories.rightMappingSpaceMap (N.map G) _ _).app d b)) = _
  unfold realizedJoinEval
  rw [joinEval_rebase (modelSrc_eq_topUnit x y) (modelTgt_eq_topUnit x y)]
  exact realizedJoinEval_map G _ _ b

set_option backward.isDefEq.respectTransparency false in
private theorem kanSrc_eq_label {X : SSet.{u}} (x y : X _⦋0⦌) :
    kanSrc (yonedaModelVertex x) (yonedaModelVertex y) (rsKan X _ _) =
      twistedYonedaKanVertex x y := by
  rw [twistedYonedaKanVertex_eq]
  apply (simplicialNerveVertexEquiv _).injective
  rw [kanSrc_obj, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem kanTgt_eq_point {X : SSet.{u}} (x y : X _⦋0⦌) :
    kanTgt (yonedaModelVertex x) (yonedaModelVertex y) (rsKan X _ _) = rightSpacesPointVertex.{u} := by
  apply (simplicialNerveVertexEquiv _).injective
  rw [kanTgt_obj, rightSpacesPointVertex, EnrichedOver.yonedaEquiv_nervePoint]
  rfl

private abbrev rmToPointed {X : SSet.{u}} (x y : X _⦋0⦌) :
    LiftValues.obj (RM x y) ⟶ RM (twistedYonedaKanVertex x y) rightSpacesPointVertex.{u} :=
  LiftValues.map (rmToWalk x y) ≫
    (walkToKanIso (yonedaModelVertex x) (yonedaModelVertex y) (rsKan X _ _)).hom ≫
    eqToHom (by rw [kanSrc_eq_label x y, kanTgt_eq_point x y])

set_option backward.isDefEq.respectTransparency false in
private theorem rmToPointed_geometric {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rmToPointed x y) := by
  apply simplicialGeometricWeakEquivalences.comp_mem
  · apply (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
    apply simplicialGeometricWeakEquivalences.comp_mem
    · apply simplicialGeometricWeakEquivalences_of_homotopyInverse
      let : (N.obj (realizationSingularCategory X)).Quasicategory :=
        (topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence X).1
      exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        (topUnit X)).1 ((SimplicialMap.isGeometricEquivalence_iff (topUnit X)).1
          (topologicalCoherentRealizationUnit_isCategoricalEquivalence X)).1 x y
    · exact simplicialGeometricWeakEquivalences.of_isIso _
  · exact simplicialGeometricWeakEquivalences.of_isIso _

set_option backward.isDefEq.respectTransparency false in
private theorem rmToPointed_join {X : SSet.{u}} (x y : X _⦋0⦌) {n : ℕ}
    (a : (RM x y).obj (op ⦋n⦌)) :
    joinEval (twistedYonedaKanVertex x y) rightSpacesPointVertex.{u}
        ((rmToPointed x y).app (op ⦋n⦌) (ULift.up a)) =
      (pointExtensionSimplex (rsKan X) (collapseTargetFunctor n ≫ rightMappingConeModel x y a)).right := by
  let A := yonedaModelVertex x
  let B := yonedaModelVertex y
  let b := (rmToWalk x y).app (op ⦋n⦌) a
  let F := realizedJoinEval (wSrc A B) (wTgt A B) b
  change joinEval _ _ ((eqToHom (by rw [kanSrc_eq_label x y, kanTgt_eq_point x y]) :
      RM (kanSrc A B (rsKan X A B)) (kanTgt A B (rsKan X A B)) ⟶
        RM (twistedYonedaKanVertex x y) rightSpacesPointVertex.{u}).app (op ⦋n⦌)
      ((LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (liftedSimplicialNerveMap (walkToKan A B (rsKan X A B)))
        (ULift.up (wSrc A B)) (ULift.up (wTgt A B))).app (op ⦋n⦌)
        ((liftedRightMappingIso (wSrc A B) (wTgt A B)).hom.app (op ⦋n⦌) (ULift.up b)))) = _
  rw [joinEval_rebase (kanSrc_eq_label x y) (kanTgt_eq_point x y), joinEval_lifted_map]
  unfold pointExtensionSimplex
  change (sharedJoinStdIso n 0).hom ≫ SSet.yonedaEquiv.symm (F.comp SSet.{u} (walkToKan A B (rsKan X A B))) =
    (HigherToposTheory.simplicialJoinStdIso n 0).hom ≫
      kanConeMap (rsKan X) (collapseTargetFunctor n ≫ rightMappingConeModel x y a)
  rw [iso_to_stdSimplex_eq (HigherToposTheory.simplicialJoinStdIso n 0) (sharedJoinStdIso n 0)]
  rw [rightMappingConeModel_walk]
  have h₀ : coneFace n ≫ F = constantFrom (ordinal n) (W (H A B)) (s (H A B)) :=
    (realizedJoinEval_face (wSrc A B) (wTgt A B) b).trans
      (congrArg (constantFrom (ordinal n) (W (H A B))) ((coherentNerveVertexEquiv _).apply_symm_apply _))
  have h₁ : F.obj (coneTip n) = t (H A B) :=
    (realizedJoinEval_tip (wSrc A B) (wTgt A B) b).trans ((coherentNerveVertexEquiv _).apply_symm_apply _)
  unfold kanConeMap
  exact congrArg (fun G ↦ (sharedJoinStdIso n 0).hom ≫ SSet.yonedaEquiv.symm G)
    (kanConeSimplex_walk (rsKan X) A B F h₀ h₁).symm

set_option backward.isDefEq.respectTransparency false in
private theorem vertexFiber_composite {X : SSet.{u}} (x y : X _⦋0⦌) :
    (twistedYonedaRightMappingToFiber x y ≫ twistedYonedaVertexFiberMap x y) ≫
      (twistedYonedaTargetFiberIso x y).hom = rmToPointed x y := by
  apply pullback.hom_ext
  · change ((twistedYonedaRightMappingToFiber x y ≫ twistedYonedaVertexFiberMap x y) ≫
        (twistedYonedaTargetFiberIso x y).hom) ≫ rightMappingFreeFace (twistedYonedaKanVertex x y) rightSpacesPointVertex.{u} =
      rmToPointed x y ≫ rightMappingFreeFace (twistedYonedaKanVertex x y) rightSpacesPointVertex.{u}
    rw [Category.assoc, twistedYonedaTargetFiberIso_fst]
    have h := reassoc_of% twistedYonedaVertexFiberMap_projection x y
    simp only [Category.assoc]
    rw [h]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨a⟩
    apply Under.UnderMorphism.ext
    change (((eqToIso (congrArg leftJoinExtensions rightSpacesPoint_eq_const)).hom.app (op ⦋n⦌))
        ((originalToPointExtensions X).app (op ⦋n⦌) (ULift.up
          ((rightMappingSpaceToTwistedArrowFiber x y ≫ twistedArrowFiberInclusion x y).app (op ⦋n⦌) a)))).right =
      ((rightMappingFreeFace (twistedYonedaKanVertex x y) rightSpacesPointVertex.{u}).app (op ⦋n⦌)
        ((rmToPointed x y).app (op ⦋n⦌) (ULift.up a))).right
    rw [HigherToposTheory.RelativeNerve.sharedSliceTransport_app rightSpacesPoint_eq_const,
      originalToPointExtensions_rightMapping_app, ← joinEval_app]
    exact (rmToPointed_join x y a).symm
  · exact (stdSimplex.isTerminalObj₀).hom_ext _ _

end WalkingFiber

/-- The direct classification in HA Proposition 5.2.1.11 on the literal
lifted product base. -/
def twistedProjectionToUnstraightenedYoneda (X : SSet.{u}) : Prop :=
  ∃ β : Over.mk (LiftValues.map (twistedArrowProjection X)) ⟶
      coherentPointedRightUnstraightening (rightYonedaLabel X),
    RightFibrationPointwiseEquivalence β

/-- The comparison with the printed right Yoneda label is an equivalence on
every vertex fiber. -/
theorem twistedProjectionYonedaMap_pointwise (X : SSet.{u}) [X.Quasicategory] :
    RightFibrationPointwiseEquivalence (twistedProjectionYonedaMap X) := by
  apply twistedProjectionYonedaMap_pointwise_of_rightMapping X
  intro x y
  let W := simplicialGeometricWeakEquivalences.{u + 1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have h : W ((twistedYonedaRightMappingToFiber x y ≫ twistedYonedaVertexFiberMap x y) ≫
      (twistedYonedaTargetFiberIso x y).hom) := by
    rw [WalkingFiber.vertexFiber_composite]
    exact WalkingFiber.rmToPointed_geometric x y
  exact (W.postcomp_iff _ _ (W.of_isIso (twistedYonedaTargetFiberIso x y).hom)).1 h

theorem twistedProjectionToUnstraightenedYoneda_holds (X : SSet.{u}) [X.Quasicategory] :
    twistedProjectionToUnstraightenedYoneda X :=
  ⟨twistedProjectionYonedaMap X, twistedProjectionYonedaMap_pointwise X⟩

theorem twistedProjection_classifiedByPrintedYoneda (X : SSet.{u}) [X.Quasicategory] :
    twistedProjectionClassifiedByPrintedYoneda X :=
  twistedProjectionClassifiedByPrintedYoneda_of_pointwise X (twistedProjectionYonedaMap_pointwise X)

/-- Classification of the original end target by restriction along the
original base map for `Z` and `E`. -/
theorem endTarget_classifiedByPrintedYoneda {K C : SSet.{u}} [C.Quasicategory]
    (Z E : K ⟶ C) : endTargetClassifiedByPrintedYoneda Z E :=
  endTarget_classified_of_twistedProjection Z E (twistedProjection_classifiedByPrintedYoneda C)

end

end HigherToposTheory.WeakExponentialLimit
