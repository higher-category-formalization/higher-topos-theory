module

public import LeanFormalizations.Quasicategories.SimplicialJoin
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Splitting a parameterized walking-arrow transformation

For a parameter `T`, a right transformation on the walking arrow is represented
on `Δ[1] × (T ⋆ Δ[0])`. Pulling the square triangulation back along the cut
`T ⋆ Δ[0] → Δ[1]` splits this prism into `(Δ[1] × T) ⋆ Δ[0]` and `T ⋆ Δ[1]`
with common face `T ⋆ Δ[0]`. The shared face records the moving diagonal.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories SimplicialSquareGluing
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit.WalkingArrowPrism

noncomputable section

private theorem augmented_pullback {A B C D : SSet.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {f : B ⟶ D} {g : C ⟶ D} (h : IsPullback a b f g)
    (i : AugmentedSimplexCategoryᵒᵖ) :
    IsPullback ((terminalAugmentation.map a).app i) ((terminalAugmentation.map b).app i)
      ((terminalAugmentation.map f).app i) ((terminalAugmentation.map g).app i) := by
  obtain ⟨i⟩ := i
  cases i with
  | star =>
    change IsPullback (𝟙 PUnit.{u+1}) (𝟙 _) (𝟙 _) (𝟙 _)
    exact .of_horiz_isIso ⟨rfl⟩
  | of i => exact h.app (op i)

/-- In each degree the cut is preserved and the two blocks pull back separately. -/
private theorem join_pullback {A B C D A' B' C' D' : SSet.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {f : B ⟶ D} {g : C ⟶ D} (h : IsPullback a b f g)
    {a' : A' ⟶ B'} {b' : A' ⟶ C'} {f' : B' ⟶ D'} {g' : C' ⟶ D'} (h' : IsPullback a' b' f' g') :
    IsPullback (simplicialJoinBifunctor.map (a ×ₘ a')) (simplicialJoinBifunctor.map (b ×ₘ b'))
      (simplicialJoinBifunctor.map (f ×ₘ f')) (simplicialJoinBifunctor.map (g ×ₘ g')) := by
  have w : simplicialJoinBifunctor.map (a ×ₘ a') ≫ simplicialJoinBifunctor.map (f ×ₘ f') =
      simplicialJoinBifunctor.map (b ×ₘ b') ≫ simplicialJoinBifunctor.map (g ×ₘ g') := by
    rw [← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp, h.w, h'.w]
  apply IsPullback.of_forall_isPullback_app
  intro d
  rw [Types.isPullback_iff]
  refine ⟨congr($(w).app d), ?_, ?_⟩
  · intro x y eq
    obtain ⟨⟨c, l, r⟩, rfl⟩ := (simplicialJoinDegreeEquiv A A' d).surjective x
    obtain ⟨⟨e, m, s⟩, rfl⟩ := (simplicialJoinDegreeEquiv A A' d).surjective y
    simp only [simplicialJoinDegreeEquiv_map, Equiv.apply_eq_iff_eq] at eq
    obtain rfl : c = e := congrArg Sigma.fst eq.1
    have u := eq_of_heq (Sigma.mk.inj eq.1).2
    have v := eq_of_heq (Sigma.mk.inj eq.2).2
    have hl := ((Types.isPullback_iff _ _ _ _).1 (augmented_pullback h _)).2.1 l m
      ⟨congrArg Prod.fst u, congrArg Prod.fst v⟩
    have hr := ((Types.isPullback_iff _ _ _ _).1 (augmented_pullback h' _)).2.1 r s
      ⟨congrArg Prod.snd u, congrArg Prod.snd v⟩
    rw [hl, hr]
  · intro x y eq
    obtain ⟨⟨c, l, r⟩, rfl⟩ := (simplicialJoinDegreeEquiv B B' d).surjective x
    obtain ⟨⟨e, m, s⟩, rfl⟩ := (simplicialJoinDegreeEquiv C C' d).surjective y
    simp only [simplicialJoinDegreeEquiv_map, Equiv.apply_eq_iff_eq] at eq
    obtain rfl : c = e := congrArg Sigma.fst eq
    have u := eq_of_heq (Sigma.mk.inj eq).2
    obtain ⟨j, hj, hj'⟩ := ((Types.isPullback_iff _ _ _ _).1 (augmented_pullback h _)).2.2 l m
      (congrArg Prod.fst u)
    obtain ⟨k, hk, hk'⟩ := ((Types.isPullback_iff _ _ _ _).1 (augmented_pullback h' _)).2.2 r s
      (congrArg Prod.snd u)
    refine ⟨simplicialJoinDegreeEquiv A A' d ⟨c, j, k⟩, ?_, ?_⟩ <;>
      simp only [simplicialJoinDegreeEquiv_map, hj, hk, hj', hk']

local notation "I" => (Δ[1] : SSet)
local notation "P" => (Δ[0] : SSet)

variable (T : SSet.{u})

abbrev pt (X : SSet.{u}) := stdSimplex.isTerminalObj₀.from X

/-- Distinguish the parameter from the cone tip. -/
@[expose] def cut : simplicialJoin T P ⟶ I :=
  simplicialJoinBifunctor.map (pt T ×ₘ 𝟙 P) ≫ (simplicialJoinStdIso 0 0).hom

private def lowerColor : simplicialJoin (I ⊗ T) P ⟶ Δ[2] :=
  simplicialJoinBifunctor.map (fst I T ×ₘ 𝟙 P) ≫ (simplicialJoinStdIso 1 0).hom

private def upperColor : simplicialJoin T I ⟶ Δ[2] :=
  simplicialJoinBifunctor.map (pt T ×ₘ 𝟙 I) ≫ (simplicialJoinStdIso 0 1).hom

/-- The triangle with the original source diagram along the bottom. -/
def lower : simplicialJoin (I ⊗ T) P ⟶ I ⊗ simplicialJoin T P :=
  lift (lowerColor T ≫ triangle10 ≫ fst _ _) (simplicialJoinBifunctor.map (snd I T ×ₘ 𝟙 P))

/-- The triangle with the original target diagram along the top. -/
def upper : simplicialJoin T I ⟶ I ⊗ simplicialJoin T P :=
  lift (upperColor T ≫ triangle01 ≫ fst _ _) (simplicialJoinBifunctor.map (𝟙 T ×ₘ pt I))

/-- Keep the initial source and the final target in the lower triangle. -/
@[expose] def lowerFace : simplicialJoin T P ⟶ simplicialJoin (I ⊗ T) P :=
  simplicialJoinBifunctor.map (lift (pt T ≫ stdSimplex.δ 1) (𝟙 T) ×ₘ 𝟙 P)

/-- Keep the final target in the upper triangle. -/
@[expose] def upperFace : simplicialJoin T P ⟶ simplicialJoin T I :=
  simplicialJoinBifunctor.map (𝟙 T ×ₘ stdSimplex.δ 0)

local macro "join_check" : tactic => `(tactic| (
  apply simplicialJoinStd_hom_ext <;>
    simp only [← Category.assoc, simplicialJoinInl_naturality, simplicialJoinInr_naturality,
      Category.id_comp, simplicialJoinStdIso_inl, simplicialJoinStdIso_inr] <;>
    (try simp only [Category.assoc, simplicialJoinStdIso_zero_zero_inl,
      simplicialJoinStdIso_zero_zero_inr, simplicialJoinStdIso_inl, simplicialJoinStdIso_inr]) <;>
    apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;>
    apply SimplexCategory.Hom.ext <;> refine DFunLike.ext _ _ fun i ↦ ?_ <;>
    fin_cases i <;> rfl))

private theorem lower_second :
    simplicialJoinBifunctor.map (pt (I : SSet.{u}) ×ₘ 𝟙 P) ≫ (simplicialJoinStdIso 0 0).hom =
      (simplicialJoinStdIso 1 0).hom ≫ triangle10 ≫ snd _ _ := by
  rw [show pt I = stdSimplex.σ 0 from stdSimplex.isTerminalObj₀.hom_ext _ _]
  join_check

private theorem upper_second :
    simplicialJoinBifunctor.map (𝟙 P ×ₘ pt (I : SSet.{u})) ≫ (simplicialJoinStdIso 0 0).hom =
      (simplicialJoinStdIso 0 1).hom ≫ triangle01 ≫ snd _ _ := by
  rw [show pt I = stdSimplex.σ 0 from stdSimplex.isTerminalObj₀.hom_ext _ _]
  join_check

private theorem lower_face_color :
    lowerFace T ≫ lowerColor T = cut T ≫ stdSimplex.δ 1 := by
  have h : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 P) ≫ (simplicialJoinStdIso 1 0).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ 1 := by join_check
  rw [cut, Category.assoc, ← h]
  simp only [lowerFace, lowerColor, ← Category.assoc,
    ← Functor.map_comp, prod_comp, lift_fst, Category.comp_id]

private theorem upper_face_color :
    upperFace T ≫ upperColor T = cut T ≫ stdSimplex.δ 1 := by
  have h : simplicialJoinBifunctor.map (𝟙 P ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ (simplicialJoinStdIso 0 1).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ 1 := by join_check
  rw [cut, Category.assoc, ← h]
  simp only [upperFace, upperColor, ← Category.assoc,
    ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]

private theorem product_pullback : IsPullback (snd I T) (fst I T) (pt T) (pt I) := by
  refine .mk' (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
  · exact fun _ _ _ h k ↦ CartesianMonoidalCategory.hom_ext _ _ k h
  · exact fun _ a b _ ↦ ⟨lift b a, lift_snd _ _, lift_fst _ _⟩

private theorem whisker_pullback :
    IsPullback (snd I _) (I ◁ cut T) (cut T) (snd I I) := by
  refine .mk' (whiskerLeft_snd _ _).symm ?_ ?_
  · intro X f g h k
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ h
    simpa only [Category.assoc, whiskerLeft_fst] using congrArg (· ≫ fst I I) k
  · intro X f g h
    refine ⟨lift (g ≫ fst _ _) f, lift_snd _ _, ?_⟩
    rw [lift_whiskerLeft, h, ← comp_lift, lift_fst_snd, Category.comp_id]

private theorem lower_pullback :
    IsPullback (lower T) (lowerColor T) (I ◁ cut T) triangle10 := by
  have h := join_pullback (product_pullback T)
    (show IsPullback (𝟙 P) (𝟙 P) (𝟙 P) (𝟙 P) from .of_horiz_isIso ⟨rfl⟩)
  have k := h.paste_vert (IsPullback.of_vert_isIso
    (show CommSq _ (simplicialJoinStdIso 1 0).hom (simplicialJoinStdIso 0 0).hom
      (triangle10 ≫ snd _ _) from ⟨lower_second⟩))
  change IsPullback _ (lowerColor T) (cut T) _ at k
  refine IsPullback.of_right ?_ ?_ (whisker_pullback T)
  · rw [lower, lift_snd]; exact k
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lower, lift_fst, Category.assoc]
    · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lower, lift_snd,
        k.w, Category.assoc]

private theorem upper_pullback :
    IsPullback (upper T) (upperColor T) (I ◁ cut T) triangle01 := by
  have h := join_pullback
    (show IsPullback (𝟙 T) (pt T) (pt T) (𝟙 P) from
      .of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩)
    (show IsPullback (pt I) (𝟙 I) (𝟙 P) (pt I) from
      .of_vert_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩)
  have k := h.paste_vert (IsPullback.of_vert_isIso
    (show CommSq _ (simplicialJoinStdIso 0 1).hom (simplicialJoinStdIso 0 0).hom
      (triangle01 ≫ snd _ _) from ⟨upper_second⟩))
  change IsPullback _ (upperColor T) (cut T) _ at k
  refine IsPullback.of_right ?_ ?_ (whisker_pullback T)
  · rw [upper, lift_snd]; exact k
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, upper, lift_fst, Category.assoc]
    · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, upper, lift_snd,
        k.w, Category.assoc]

/-- The diagonal collapses only the parameter block, not the walking arrow. -/
theorem lowerFace_lower : lowerFace T ≫ lower T = lift (cut T) (𝟙 _) := by
  rw [lower, comp_lift, ← Category.assoc, lower_face_color, Category.assoc,
    δ₁_triangle10_assoc,
    diagonal, lift_fst, Category.comp_id]
  congr 1
  rw [lowerFace, ← Functor.map_comp, prod_comp, lift_snd, Category.comp_id]
  exact simplicialJoinBifunctor.map_id _

theorem upperFace_upper : upperFace T ≫ upper T = lift (cut T) (𝟙 _) := by
  rw [upper, comp_lift, ← Category.assoc, upper_face_color, Category.assoc,
    δ₁_triangle01_assoc,
    diagonal, lift_fst, Category.comp_id]
  congr 1
  rw [upperFace, ← Functor.map_comp, prod_comp, Category.comp_id,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 0 ≫ pt I) (𝟙 _)]
  exact simplicialJoinBifunctor.map_id _

private theorem diagonal_pullback :
    IsPullback (lift (cut T) (𝟙 _)) (cut T) (I ◁ cut T) diagonal := by
  refine IsPullback.of_right ?_ ?_ (whisker_pullback T)
  · rw [lift_snd, diagonal, lift_snd]
    exact .of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  · rw [lift_whiskerLeft, Category.id_comp, diagonal, comp_lift, Category.comp_id]

/-- The two cone restrictions determine the entire right-transformation prism,
with exactly one compatibility on the diagonal, for every parameter simplicial set. -/
theorem isPushout : IsPushout (lowerFace T) (upperFace T) (lower T) (upper T) := by
  have l := lower_pullback T
  have r := upper_pullback T
  have a := IsPullback.of_right (h₁₁ := lowerFace T) (h₂₁ := stdSimplex.δ 1)
    (v₁₁ := cut T) (by rw [lowerFace_lower, δ₁_triangle10]; exact diagonal_pullback T)
    (lower_face_color T) l
  have b := IsPullback.of_right (h₁₁ := upperFace T) (h₂₁ := stdSimplex.δ 1)
    (v₁₁ := cut T) (by rw [upperFace_upper, δ₁_triangle01]; exact diagonal_pullback T)
    (upper_face_color T) r
  have : Mono (stdSimplex.δ (1 : Fin 3) : (I : SSet.{u}) ⟶ Δ[2]) :=
    mono_of_mono_fac (show stdSimplex.δ 1 ≫ stdSimplex.σ 0 = 𝟙 (I : SSet.{u}) by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      refine DFunLike.ext _ _ fun i ↦ ?_
      fin_cases i <;> rfl)
  exact (Adhesive.van_kampen SimplicialSquareGluing.isPushout _ _ _ _ _ _ _ _ a b
    l.toCommSq r.toCommSq ⟨by rw [lowerFace_lower, upperFace_upper]⟩).2 ⟨l, r⟩

open AugmentedSimplexCategory

private theorem bottom_fst :
    stdSimplex.map (inl' ⦋1⦌ ⦋0⦌) ≫ triangle10.{u} ≫ fst _ _ = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

private theorem top_fst :
    stdSimplex.map (inr' ⦋0⦌ ⦋1⦌) ≫ triangle01.{u} ≫ fst _ _ = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

@[reassoc]
theorem inl_lower : simplicialJoinInl _ _ ≫ lower T = I ◁ simplicialJoinInl T P := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lower, Category.assoc, lift_fst, whiskerLeft_fst, lowerColor]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinStdIso_inl,
      bottom_fst, Category.comp_id]
  · rw [Category.assoc, lower, lift_snd, simplicialJoinInl_naturality, whiskerLeft_snd]

@[reassoc]
theorem inr_upper : simplicialJoinInr _ _ ≫ upper T =
    lift (𝟙 I) (pt I ≫ simplicialJoinInr T P) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [upper, Category.assoc, lift_fst, upperColor]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      ← Category.assoc, simplicialJoinStdIso_inr, top_fst]
  · rw [Category.assoc, upper, lift_snd, simplicialJoinInr_naturality, lift_snd]

@[reassoc]
theorem inr_lower : simplicialJoinInr _ _ ≫ lower T = stdSimplex.δ 0 ≫
    lift (𝟙 I) (pt I ≫ simplicialJoinInr T P) := by
  rw [← inr_upper, ← Category.assoc, ← simplicialJoinInr_naturality (𝟙 T),
    Category.assoc, show simplicialJoinBifunctor.map (𝟙 T ×ₘ stdSimplex.δ 0) = upperFace T from rfl,
    ← (isPushout T).w, ← Category.assoc, lowerFace, simplicialJoinInr_naturality,
    Category.id_comp]

@[reassoc]
theorem inl_upper : simplicialJoinInl _ _ ≫ upper T =
    lift (pt T ≫ stdSimplex.δ 1) (𝟙 T) ≫ I ◁ simplicialJoinInl T P := by
  rw [← inl_lower, ← Category.assoc, ← simplicialJoinInl_naturality _ (𝟙 P),
    Category.assoc, show simplicialJoinBifunctor.map
      (lift (pt T ≫ stdSimplex.δ 1) (𝟙 T) ×ₘ 𝟙 P) = lowerFace T from rfl,
    (isPushout T).w, ← Category.assoc, upperFace, simplicialJoinInl_naturality,
    Category.id_comp]

variable {T} {U : SSet.{u}} (k : U ⟶ T)

@[reassoc]
theorem lower_naturality :
    simplicialJoinBifunctor.map ((I ◁ k) ×ₘ 𝟙 P) ≫ lower T =
      lower U ≫ I ◁ simplicialJoinBifunctor.map (k ×ₘ 𝟙 P) := by
  simp only [lower, comp_lift, lift_whiskerLeft, lowerColor, ← Category.assoc,
    ← Functor.map_comp, prod_comp, whiskerLeft_fst, whiskerLeft_snd, Category.id_comp]

@[reassoc]
theorem upper_naturality :
    simplicialJoinBifunctor.map (k ×ₘ 𝟙 I) ≫ upper T =
      upper U ≫ I ◁ simplicialJoinBifunctor.map (k ×ₘ 𝟙 P) := by
  simp only [upper, comp_lift, lift_whiskerLeft, upperColor, ← Category.assoc,
    ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id,
    stdSimplex.isTerminalObj₀.hom_ext (k ≫ pt T) (pt U)]

@[reassoc]
theorem lowerFace_naturality :
    simplicialJoinBifunctor.map (k ×ₘ 𝟙 P) ≫ lowerFace T =
      lowerFace U ≫ simplicialJoinBifunctor.map ((I ◁ k) ×ₘ 𝟙 P) := by
  simp only [lowerFace, ← Functor.map_comp, prod_comp, comp_lift, lift_whiskerLeft,
    Category.id_comp, Category.comp_id, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (k ≫ pt T) (pt U)]

@[reassoc]
theorem upperFace_naturality :
    simplicialJoinBifunctor.map (k ×ₘ 𝟙 P) ≫ upperFace T =
      upperFace U ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 I) := by
  simp only [upperFace, ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]

end

end HigherToposTheory.WeakExponentialLimit.WalkingArrowPrism
