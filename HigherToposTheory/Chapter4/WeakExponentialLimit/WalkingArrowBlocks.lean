module

import all HigherToposTheory.Chapter4.WeakExponentialLimit.WalkingArrowTransformations
public import HigherToposTheory.Chapter4.WeakExponentialLimit.WalkingArrowTransformations
public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrow
public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonInduction
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonInduction
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all LeanFormalizations.Quasicategories.RightMappingSpaces
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Evaluating the two blocks of a cone on twisted arrows

A pair of simplices on opposite sides of a join gives a twisted simplex across
its cut. This realizes the three maps from the cone cospan of a walking-arrow
transformation to the section cospan of its end.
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

variable {A B A' B' C D T U : SSet.{u}}

private def blockSimplex {d : SimplexCategory} (a : A.obj (op d)) (b : B.op.obj (op d)) :
    (twistedArrow (J A B)).obj (op d) :=
  SSet.yonedaEquiv (X := J A B) (n := tensorObjOf d d)
    ((joinIso d.len d.len).inv ≫ joinMap
      (SSet.yonedaEquiv.symm a ×ₘ SSet.yonedaEquiv.symm (opObjEquiv b)))

private theorem join_nat {m n k l : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (g : ⦋k⦌ ⟶ ⦋l⦌) :
    stdSimplex.map (tensorHomOf f g) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n l).inv =
      (joinIso m k).inv ≫ joinMap (stdSimplex.map f ×ₘ stdSimplex.map g) := by
  have h := congrArg (fun a ↦ (joinIso m k).inv ≫ a ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n l).inv)
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u} f g)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h
  exact h.symm

private theorem yon_nat {m n : ℕ} (f g : ⦋m⦌ ⟶ ⦋n⦌)
    (i : Δ[n] ⟶ A) (j : Δ[n] ⟶ B) :
    (J A B).map (tensorHomOf f g).op
      (SSet.yonedaEquiv (n := tensorObjOf ⦋n⦌ ⦋n⦌) ((joinIso n n).inv ≫ joinMap (i ×ₘ j))) =
    SSet.yonedaEquiv (n := tensorObjOf ⦋m⦌ ⦋m⦌) ((joinIso m m).inv ≫
      joinMap ((stdSimplex.map f ≫ i) ×ₘ (stdSimplex.map g ≫ j))) := by
  rw [SSet.yonedaEquiv_naturality (tensorHomOf f g), ← Category.assoc, join_nat,
      Category.assoc, ← Functor.map_comp, prod_comp]

/-- Concatenate the two blocks, reversing the simplex action on the second. -/
def blocks (a : D ⟶ A) (b : D ⟶ B.op) : D ⟶ twistedArrow (J A B) where
  app d := ↾fun z ↦ blockSimplex (a.app d z) (b.app d z)
  naturality {d e} f := by
    obtain ⟨⟨n⟩⟩ := d
    obtain ⟨⟨m⟩⟩ := e
    apply ConcreteCategory.hom_ext
    intro z
    change blockSimplex (a.app _ (D.map f z)) (b.app _ (D.map f z)) =
      (J A B).map (tensorHomOf f.unop (SimplexCategory.rev.map f.unop)).op
        (blockSimplex (a.app _ z) (b.app _ z))
    rw [a.naturality_apply, b.naturality_apply]
    have h : SSet.yonedaEquiv.symm (opObjEquiv (B.op.map f (b.app _ z))) =
        stdSimplex.map (SimplexCategory.rev.map f.unop) ≫
          SSet.yonedaEquiv.symm (opObjEquiv (b.app _ z)) :=
      (SSet.yonedaEquiv_symm_naturality_left _ _).symm
    have ha : SSet.yonedaEquiv.symm (A.map f (a.app _ z)) =
        stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm (a.app _ z) :=
      (SSet.yonedaEquiv_symm_naturality_left f.unop _).symm
    unfold blockSimplex
    rw [h, ha]
    exact (yon_nat (m := m) (n := n) f.unop (SimplexCategory.rev.map f.unop)
      (SSet.yonedaEquiv.symm (a.app _ z)) (SSet.yonedaEquiv.symm (opObjEquiv (b.app _ z)))).symm

@[reassoc]
theorem blocks_source (a : D ⟶ A) (b : D ⟶ B.op) :
    blocks a b ≫ twistedArrowSource _ = a ≫ J₁ A B := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  change (J A B).map (inl' ⦋n⦌ ⦋n⦌).op (blockSimplex (a.app _ z) (b.app _ z)) =
    (J₁ A B).app _ (a.app _ z)
  unfold blockSimplex
  rw [SSet.yonedaEquiv_naturality (inl' ⦋n⦌ ⦋n⦌),
    ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, Category.assoc,
    Iso.hom_inv_id_assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

@[reassoc]
theorem blocks_target (a : D ⟶ A) (b : D ⟶ B.op) :
    blocks a b ≫ twistedArrowTarget _ = b ≫ opFunctor.map (J₂ A B) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply opObjEquiv.injective
  change opObjEquiv ((twistedArrowTarget _).app _ (blockSimplex (a.app _ z) (b.app _ z))) =
    opObjEquiv ((opFunctor.map (J₂ A B)).app _ (b.app _ z))
  rw [twistedArrowTarget_app, opFunctor_map, Equiv.apply_symm_apply]
  unfold blockSimplex
  rw [SSet.yonedaEquiv_naturality (inr' ⦋n⦌ ⦋n⦌),
    ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, Category.assoc,
    Iso.hom_inv_id_assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

@[reassoc]
theorem comp_blocks (k : U ⟶ D) (a : D ⟶ A) (b : D ⟶ B.op) :
    k ≫ blocks a b = blocks (k ≫ a) (k ≫ b) := by rfl

@[reassoc]
theorem blocks_map (a : D ⟶ A) (b : D ⟶ B.op) (i : A ⟶ A') (j : B ⟶ B') :
    blocks a b ≫ twistedArrowMap (joinMap (i ×ₘ j)) = blocks (a ≫ i) (b ≫ opFunctor.map j) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  change (joinMap (i ×ₘ j)).app (op (tensorObjOf ⦋n⦌ ⦋n⦌)) (blockSimplex (a.app _ z) (b.app _ z)) =
    blockSimplex (i.app _ (a.app _ z)) ((opFunctor.map j).app _ (b.app _ z))
  have hl : SSet.yonedaEquiv.symm (i.app _ (a.app (op ⦋n⦌) z)) =
      SSet.yonedaEquiv.symm (a.app _ z) ≫ i := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hr : SSet.yonedaEquiv.symm (opObjEquiv ((opFunctor.map j).app _ (b.app (op ⦋n⦌) z))) =
      SSet.yonedaEquiv.symm (opObjEquiv (b.app _ z)) ≫ j := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      opFunctor_map, Equiv.apply_symm_apply]
  unfold blockSimplex
  rw [← SSet.yonedaEquiv_comp, Category.assoc, ← Functor.map_comp, prod_comp, hl, hr]

variable {K : SSet.{u}}

private def coneSection {x : K ⟶ C} {y : K ⟶ C.op}
    (a : K ⊗ T ⟶ A) (b : K ⊗ T ⟶ B.op) (q : J A B ⟶ C)
    (ha : a ≫ J₁ A B ≫ q = fst _ _ ≫ x)
    (hb : b ≫ opFunctor.map (J₂ A B ≫ q) = fst _ _ ≫ y) : T ⟶ MappingEnd x y :=
  (sectionSpaceHomEquiv (twistedArrowProjection C) _ T).symm
    ⟨blocks a b ≫ twistedArrowMap q, by
      apply prod.hom_ext
      · rw [Category.assoc, twistedArrowProjection_fst, Category.assoc, Category.assoc, prod.lift_fst,
          twistedArrowMap_source, blocks_source_assoc, ha]
      · rw [Category.assoc, twistedArrowProjection_snd, Category.assoc, Category.assoc, prod.lift_snd,
          twistedArrowMap_target, blocks_target_assoc, ← Functor.map_comp, hb]⟩

local notation "op₀" => Iso.inv (stdSimplex.opIso ⦋0⦌)
local notation "op₁" => Iso.inv (stdSimplex.opIso ⦋1⦌)
local notation "sec" => sectionSpaceHomEquiv (twistedArrowProjection C)

variable (Z E : (I : SSet.{u}) ⟶ C)

/-- Concatenate the variable source with the fixed target. -/
def lowerRight : Lower Z E ⟶ walkingArrowRightEnd Z E := by
  let q := lowerEquiv Z E _ (𝟙 _)
  refine coneSection (𝟙 _) (fst _ _ ≫ stdSimplex.σ 0 ≫ op₀) q.val ?_ ?_
  · rw [Category.id_comp, q.property.1]
  · rw [q.property.2, ← atFinish E, Category.assoc, Category.assoc]

/-- Concatenate the fixed source with the reversed variable target. -/
def upperLeft : Upper Z E ⟶ walkingArrowLeftEnd Z E := by
  let q := upperEquiv Z E _ (𝟙 _)
  refine coneSection (snd _ _) (fst _ _ ≫ op₁) q.val ?_ ?_
  · rw [q.property.1, SSet.comp_const, show stdSimplex.δ 1 ≫ Z = SSet.const (start Z) from
      (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm), SSet.comp_const, SSet.comp_const]
  · rw [q.property.2, Category.assoc]

/-- Concatenate the blocks at the common diagonal. -/
def middleEnd : Middle Z E ⟶ walkingArrowMiddleEnd Z E := by
  let q := middleEquiv Z E _ (𝟙 _)
  refine coneSection (snd _ _) (fst _ _ ≫ op₀) q.val ?_ ?_
  · rw [q.property.1, SSet.comp_const, show stdSimplex.δ 1 ≫ Z = SSet.const (start Z) from
      (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm), SSet.comp_const]
  · rw [q.property.2, ← atFinish E, Category.assoc]

theorem lowerRight_val (s : T ⟶ Lower Z E) :
    (sec _ T (s ≫ lowerRight Z E)).val =
      blocks (𝟙 _) (fst I T ≫ stdSimplex.σ 0 ≫ op₀) ≫ twistedArrowMap (lowerEquiv Z E T s).val := by
  rw [sectionSpaceHomEquiv_comp_param, lowerRight, coneSection, Equiv.apply_symm_apply]
  dsimp only
  have h := lowerEquiv_natural Z E s (𝟙 _)
  rw [Category.comp_id] at h
  rw [comp_blocks_assoc, Category.comp_id, whiskerLeft_fst_assoc, h, twistedArrowMap_comp,
    blocks_map_assoc, Category.id_comp, opFunctor.map_id, Category.comp_id]

theorem upperLeft_val (s : T ⟶ Upper Z E) :
    (sec _ T (s ≫ upperLeft Z E)).val =
      blocks (snd I T) (fst I T ≫ op₁) ≫ twistedArrowMap (upperEquiv Z E T s).val := by
  rw [sectionSpaceHomEquiv_comp_param, upperLeft, coneSection, Equiv.apply_symm_apply]
  dsimp only
  rw [comp_blocks_assoc, whiskerLeft_snd, whiskerLeft_fst_assoc]
  have h := upperEquiv_natural Z E s (𝟙 _)
  rw [Category.comp_id] at h
  rw [h, twistedArrowMap_comp, blocks_map_assoc, opFunctor.map_id, Category.comp_id]

theorem middleEnd_val (s : T ⟶ Middle Z E) :
    (sec _ T (s ≫ middleEnd Z E)).val =
      blocks (snd P T) (fst P T ≫ op₀) ≫ twistedArrowMap (middleEquiv Z E T s).val := by
  rw [sectionSpaceHomEquiv_comp_param, middleEnd, coneSection, Equiv.apply_symm_apply]
  dsimp only
  rw [comp_blocks_assoc, whiskerLeft_snd, whiskerLeft_fst_assoc]
  have h := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality
    (start Z) (finish E) s (𝟙 _)
  rw [Category.comp_id] at h
  change _ = joinMap (s ×ₘ 𝟙 P) ≫ (middleEquiv Z E _ (𝟙 _)).val at h
  rw [middleEquiv, h, twistedArrowMap_comp, blocks_map_assoc, opFunctor.map_id, Category.comp_id]

private theorem restrict_val {X Y : SSet.{u}} (p : X ⟶ Y) {g : B ⟶ Y} {g' : A ⟶ Y}
    (k : A ⟶ B) (h : k ≫ g = g') (s : T ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv p g' _ (s ≫ sectionSpaceRestrictTo p k h)).val =
      (k ▷ T) ≫ (sectionSpaceHomEquiv p g _ s).val := by
  rw [sectionSpaceRestrictTo_eq, ← Category.assoc, sectionSpaceHomEquiv_eqToHom _ h,
    sectionSpaceHomEquiv_restriction]

private theorem rev_endpoint (i j : Fin 2) (h : i ≠ j) :
    (stdSimplex.δ i : (P : SSet.{u}) ⟶ I) ≫ op₁ = op₀ ≫ opFunctor.map (stdSimplex.δ j) := by
  apply SSet.yonedaEquiv.injective
  apply opObjEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun k ↦ ?_
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact (h rfl).elim
  · rfl
  · rfl
  · exact (h rfl).elim

theorem upperLeft_middle :
    upperLeft Z E ≫ walkingArrowLeftMiddle Z E = upperMiddle Z E ≫ middleEnd Z E := by
  apply (sec _ _).injective
  apply Subtype.ext
  have h := upperLeft_val Z E (𝟙 _)
  rw [Category.id_comp] at h
  have g := middleEquiv_upperMiddle Z E (𝟙 _)
  rw [Category.id_comp] at g
  rw [walkingArrowLeftMiddle, restrict_val, h, middleEnd_val, g,
    upperFace, twistedArrowMap_comp, blocks_map_assoc, comp_blocks_assoc,
    whiskerRight_snd, whiskerRight_fst_assoc, Category.comp_id, Category.assoc,
    rev_endpoint 1 0 (by decide)]

theorem lowerRight_middle :
    lowerRight Z E ≫ walkingArrowRightMiddle Z E = lowerMiddle Z E ≫ middleEnd Z E := by
  apply (sec _ _).injective
  apply Subtype.ext
  have h := lowerRight_val Z E (𝟙 _)
  rw [Category.id_comp] at h
  have g := middleEquiv_lowerMiddle Z E (𝟙 _)
  rw [Category.id_comp] at g
  rw [walkingArrowRightMiddle, restrict_val, h, middleEnd_val, g,
    lowerFace, twistedArrowMap_comp, blocks_map_assoc, comp_blocks_assoc,
    whiskerRight_fst_assoc, Category.comp_id, opFunctor.map_id, Category.comp_id,
    comp_lift, Category.comp_id]
  rw [← Category.assoc (stdSimplex.δ 1),
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 1 ≫ stdSimplex.σ 0) (𝟙 _), Category.id_comp]
  congr 2
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerRight_fst, lift_fst, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (snd _ _ ≫ pt _) (fst _ _)]
  · rw [whiskerRight_snd, lift_snd]

end

end HigherToposTheory.WeakExponentialLimit.WalkingArrowPrism
