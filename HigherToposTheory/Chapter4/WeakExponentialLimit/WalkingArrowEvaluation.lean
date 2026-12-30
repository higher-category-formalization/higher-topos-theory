module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.WalkingArrowBlocks
import all HigherToposTheory.Chapter4.WeakExponentialLimit.WalkingArrowBlocks
import all HigherToposTheory.Chapter4.WeakExponentialLimit.WalkingArrowPrism
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrow
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonInduction
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all LeanFormalizations.Quasicategories.RightMappingSpaces
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# The comparison map on the walking-arrow prism

We compute the restrictions of the original `rightTransformationsToEnd` to
both twisted legs, including the collapse of the second ordinal block.
-/

public section

set_option autoImplicit false

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories AugmentedSimplexCategory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit.WalkingArrowPrism

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "J" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "J₁" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "J₂" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "joinMap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
local notation "joinIso" => LeanFormalizations.Quasicategories.simplicialJoinStdIso
local notation "I" => (Δ[1] : SSet)
local notation "P" => (Δ[0] : SSet)
local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "RMHom" => LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv

variable {A B C D T : SSet.{u}}

local notation "op₀" => Iso.inv (stdSimplex.opIso ⦋0⦌)

private theorem point_val {y : C _⦋0⦌} (s : T ⟶ pointOvercategory y)
    (n : ℕ) (z : T _⦋n⦌) :
    (s.app _ z).right = joinMap (SSet.yonedaEquiv.symm z ×ₘ 𝟙 P) ≫
      (((simplicialJoinUnderRightAdjunction P).homEquiv T (Under.mk (SSet.const y))).symm s).right := by
  let e := (simplicialJoinUnderRightAdjunction P).homEquiv T (Under.mk (SSet.const y))
  have h := simplicialJoinUnderRight_homEquiv_app_right (e.symm s) (op ⦋n⦌) z
  change ((e (e.symm s)).app _ z).right = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- A constant second block effects exactly the ordinal collapse used by the
canonical right mapping space to twisted-arrow fiber map. -/
theorem blocks_point (x y : C _⦋0⦌) (s : T ⟶ RM x y) (b : T ⟶ (P).op) :
    blocks (𝟙 T) b ≫ twistedArrowMap (RMHom T x y s).val =
      s ≫ rightMappingSpaceToTwistedArrowFiber x y ≫ twistedArrowFiberInclusion x y := by
  rw [rightMappingSpaceToTwistedArrowFiber_inclusion, ← Category.assoc]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  change (RMHom T x y s).val.app (op (tensorObjOf ⦋n⦌ ⦋n⦌)) (blockSimplex z (b.app _ z)) =
    collapseOvercategorySimplex ⦋n⦌ ((s ≫ pullback.fst _ _).app _ z)
  unfold blockSimplex collapseOvercategorySimplex pointOvercategorySimplexMap
  rw [← SSet.yonedaEquiv_comp, point_val]
  have hb : SSet.yonedaEquiv.symm (opObjEquiv (b.app (op ⦋n⦌) z)) =
      stdSimplex.map (collapseToPoint ⦋n⦌) := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hb, Category.assoc]
  have hj := join_nat.{u} (m := n) (n := n) (k := n) (l := 0) (𝟙 _) (collapseToPoint ⦋n⦌)
  rw [CategoryTheory.Functor.map_id] at hj
  refine congrArg (SSet.yonedaEquiv (n := tensorObjOf ⦋n⦌ ⦋n⦌)) ?_
  change _ = stdSimplex.map (tensorHomOf (𝟙 ⦋n⦌) (collapseToPoint ⦋n⦌)) ≫
    (joinIso n 0).inv ≫ joinMap (SSet.yonedaEquiv.symm z ×ₘ 𝟙 P) ≫ (RMHom T x y s).val
  rw [← Category.assoc (stdSimplex.map _), hj, Category.assoc, ← Category.assoc (joinMap _),
    ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]

private theorem tw_ext {s t : D ⟶ twistedArrow I}
    (hl : s ≫ twistedArrowSource I = t ≫ twistedArrowSource I)
    (hr : s ≫ twistedArrowTarget I = t ≫ twistedArrowTarget I) : s = t := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.objEquiv.injective
  apply ordinal_ext (d := d.unop)
  · have h := congr($(hl).app d z)
    change (I).map (inl' d.unop d.unop).op (s.app d z) = (I).map _ (t.app d z) at h
    rw [stdSimplex.map_apply, stdSimplex.map_apply, Equiv.apply_eq_iff_eq] at h
    intro i
    exact congrArg (fun f ↦ f.toOrderHom i) h
  · have h := congrArg opObjEquiv congr($(hr).app d z)
    change (I).map (inr' d.unop d.unop).op (s.app d z) = (I).map _ (t.app d z) at h
    rw [stdSimplex.map_apply, stdSimplex.map_apply, Equiv.apply_eq_iff_eq] at h
    intro i
    exact congrArg (fun f ↦ f.toOrderHom i) h

private theorem pair_ext {X Y : SSet.{u}} {s t : D ⟶ twistedArrow (X ⊗ Y)}
    (hl : s ≫ twistedArrowMap (fst _ _) = t ≫ twistedArrowMap (fst _ _))
    (hr : s ≫ twistedArrowMap (snd _ _) = t ≫ twistedArrowMap (snd _ _)) : s = t := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  exact Prod.ext congr($(hl).app d z) congr($(hr).app d z)

variable (Z E : (I : SSet.{u}) ⟶ C)

private theorem prism_val (v : I ⟶ twistedArrow I) (s : T ⟶ RightTransformations Z E)
    (a : I ⊗ T ⟶ A) (b : I ⊗ T ⟶ B.op) (k : J A B ⟶ I ⊗ J T P)
    (i : A ⟶ T) (j : B ⟶ P)
    (hs : a ≫ J₁ A B ≫ k ≫ fst _ _ = fst _ _ ≫ v ≫ twistedArrowSource _)
    (ht : b ≫ opFunctor.map (J₂ A B ≫ k ≫ fst _ _) = fst _ _ ≫ v ≫ twistedArrowTarget _)
    (hk : k ≫ snd _ _ = joinMap (i ×ₘ j)) (hi : a ≫ i = snd _ _) :
    (v ▷ T) ≫ (sectionSpaceHomEquiv (twistedArrowProjection C) _ _
      (s ≫ rightTransformationsToEnd Z E)).val =
    blocks a b ≫ twistedArrowMap (k ≫ (prismEquiv Z E T s).val) := by
  let q := (RMHom T (diagramVertex Z) (diagramVertex E) s).val
  rw [rightTransformationEndFamily_of_test]
  change _ ≫ _ ≫ _ ≫ _ ≫ twistedArrowMap ((ihom.ev I).app C) =
    _ ≫ twistedArrowMap (k ≫ uncurry q)
  rw [uncurry_eq, twistedArrowMap_comp, twistedArrowMap_comp, ← Category.assoc,
    ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ twistedArrowMap ((ihom.ev I).app C))
  apply pair_ext
  · have hf : twistedPair I ((ihom I).obj C) ≫ twistedArrowMap (fst _ _) = fst _ _ := rfl
    simp only [Category.assoc, hf, lift_fst, whiskerLeft_fst, whiskerRight_fst,
      ← twistedArrowMap_comp]
    apply tw_ext
    · simp only [Category.assoc, twistedArrowMap_source, blocks_source_assoc, hs]
    · simp only [Category.assoc, twistedArrowMap_target, blocks_target_assoc, ← Functor.map_comp, ht]
  · have hb := blocks_point (diagramVertex Z) (diagramVertex E) s (pt T ≫ op₀)
    change _ = s ≫ transformationArrows Z E at hb
    have hf : twistedPair I ((ihom I).obj C) ≫ twistedArrowMap (snd _ _) = snd _ _ := rfl
    simp only [Category.assoc, hf, lift_snd, whiskerLeft_snd_assoc, whiskerRight_snd_assoc,
      ← twistedArrowMap_comp, whiskerLeft_snd]
    rw [← hb, comp_blocks_assoc, Category.comp_id, ← Category.assoc k, hk,
      twistedArrowMap_comp, blocks_map_assoc, hi]
    have e : snd I T ≫ pt T ≫ op₀ = b ≫ opFunctor.map j := by
      apply (cancel_mono (stdSimplex.opIso ⦋0⦌).hom).mp
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [e]

/-- The original comparison on the left leg is the upper triangle map. -/
theorem comparison_left :
    rightTransformationsToEnd Z E ≫ walkingArrowEndLeft Z E = toUpper Z E ≫ upperLeft Z E := by
  apply (sectionSpaceHomEquiv (twistedArrowProjection C) _ _).injective
  apply Subtype.ext
  have h := upperEquiv_toUpper Z E (𝟙 _)
  rw [Category.id_comp] at h
  rw [walkingArrowEndLeft, restrict_val, upperLeft_val, h,
    ← Category.id_comp (rightTransformationsToEnd Z E)]
  apply prism_val Z E walkingArrowTwLeft (𝟙 _) _ _ (upper _) (𝟙 _) (pt I)
  · rw [inl_upper_assoc, whiskerLeft_fst, lift_fst, walkingArrowTwLeft_source,
      ← Category.assoc, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (snd _ _ ≫ pt _) (fst _ _ ≫ stdSimplex.σ 0)]
  · rw [inr_upper_assoc, lift_fst, opFunctor.map_id, Category.comp_id, walkingArrowTwLeft_target]
  · exact lift_snd _ _
  · rw [Category.comp_id]

/-- The original comparison on the right leg is the lower triangle map. -/
theorem comparison_right :
    rightTransformationsToEnd Z E ≫ walkingArrowEndRight Z E = toLower Z E ≫ lowerRight Z E := by
  apply (sectionSpaceHomEquiv (twistedArrowProjection C) _ _).injective
  apply Subtype.ext
  have h := lowerEquiv_toLower Z E (𝟙 _)
  rw [Category.id_comp] at h
  rw [walkingArrowEndRight, restrict_val, lowerRight_val, h,
    ← Category.id_comp (rightTransformationsToEnd Z E)]
  apply prism_val Z E walkingArrowTwRight (𝟙 _) _ _ (lower _) (snd _ _) (𝟙 _)
  · rw [inl_lower_assoc, whiskerLeft_fst, Category.id_comp, walkingArrowTwRight_source,
      Category.comp_id]
  · rw [inr_lower_assoc, lift_fst, Category.comp_id, walkingArrowTwRight_target,
      Category.assoc, Category.assoc]
  · exact lift_snd _ _
  · rw [Category.id_comp]

end

end HigherToposTheory.WeakExponentialLimit.WalkingArrowPrism
