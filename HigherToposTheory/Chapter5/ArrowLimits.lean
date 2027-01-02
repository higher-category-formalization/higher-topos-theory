module

public import HigherToposTheory.Chapter2.LocallyCartesianCriterion
public import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
public import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
public import HigherToposTheory.Chapter2.StrongFinality
public import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter2.LeftAnodyneProducts
import HigherToposTheory.Chapter2.RightMappingSpaces
public import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
public import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanQuillenCriterion
public import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
public import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
public import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise
public import LeanFormalizations.Quasicategories.SimplicialJoinMonoidal
public import LeanFormalizations.Quasicategories.SimplicialJoinPushouts
public import LeanFormalizations.Quasicategories.SimplicialJoinStdEvaluation
public import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
public import LeanFormalizations.Quasicategories.SimplicialJoinUnderColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Pointwise limits in arrow ∞-categories and skeletal fiber induction

This module provides two self-contained simplicial-set results used in the proof of
HTT Proposition 5.2.8.6 (7)–(8):

1. **Exact join–product pushout and pointwise limits in `Fun(Δ¹, C)`**:
   For arbitrary simplicial sets `A, B`, there is an exact pushout square
   `((Δ¹ ⊗ A) ⋆ B) ∪_{A ⋆ B} (A ⋆ (Δ¹ ⊗ B)) ≅ Δ¹ ⊗ (A ⋆ B)`.
   Specializing to `A = Δ⁰` yields an exact cone identification
   `Δ⁰ ⋆ ((Δ¹ ⊗ K) ∪_K (Δ⁰ ⋆ K)) ≅ Δ¹ ⊗ (Δ⁰ ⋆ K)`.
   Together these prove that in `Fun(Δ¹, C)` (for a quasicategory `C`), a cone is a limit
   diagram whenever both endpoint evaluations are limit diagrams, and conversely whenever `C`
   admits `K`-indexed limits.

2. **Skeletal induction for overcategory fibers along `Δ¹ ⊗ K`**:
   For a quasicategory `U`, vertex `b : Δ⁰ ⟶ U`, and `H : Δ¹ ⊗ K ⟶ U`, if the fiber restriction
   map `U_{/H|_x} ×_U {b} ⟶ U_{/H|_{1,x}} ×_U {b}` is a trivial Kan fibration at every vertex
   `x ∈ K₀`, then `U_{/H} ×_U {b} ⟶ U_{/H|_1} ×_U {b}` is a trivial Kan fibration.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.Chapter5.ArrowLimits

noncomputable section

abbrev tAug := @LeanFormalizations.Quasicategories.terminalAugmentation.{u}
abbrev sJoin := @LeanFormalizations.Quasicategories.simplicialJoin.{u}
abbrev sJoinBif := @LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}
abbrev sJoinInl := @LeanFormalizations.Quasicategories.simplicialJoinInl.{u}
abbrev sJoinInr := @LeanFormalizations.Quasicategories.simplicialJoinInr.{u}
abbrev sJoinStdIso := @LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u}
abbrev sJoinDegEquiv := @LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv.{u}
abbrev sJoinCutTerms := @LeanFormalizations.Quasicategories.simplicialJoinCutTerms.{u}
abbrev jCutObj := @LeanFormalizations.Quasicategories.joinCutObject
abbrev toPt := @SSet.stdSimplex.isTerminalObj₀.{u}.from

/-! ## Section 1: Exact join–product pushout and cone–cylinder isomorphism -/

/-- The left leg `(Δ¹ ⊗ A) ⋆ B ⟶ Δ¹ ⊗ (A ⋆ B)` of the exact join–product pushout. -/
@[expose] def intervalJoinLeft (A B : SSet.{u}) :
    sJoin ((Δ[1] : SSet.{u}) ⊗ A) B ⟶
      (Δ[1] : SSet.{u}) ⊗ sJoin A B :=
  CartesianMonoidalCategory.lift
    (sJoinBif.map (fst (Δ[1] : SSet.{u}) A ×ₘ toPt B) ≫
      (sJoinStdIso 1 0).hom ≫
      stdSimplex.σ (1 : Fin 2))
    (sJoinBif.map (snd (Δ[1] : SSet.{u}) A ×ₘ 𝟙 B))

/-- The right leg `A ⋆ (Δ¹ ⊗ B) ⟶ Δ¹ ⊗ (A ⋆ B)` of the exact join–product pushout. -/
@[expose] def intervalJoinRight (A B : SSet.{u}) :
    sJoin A ((Δ[1] : SSet.{u}) ⊗ B) ⟶
      (Δ[1] : SSet.{u}) ⊗ sJoin A B :=
  CartesianMonoidalCategory.lift
    (sJoinBif.map (toPt A ×ₘ fst (Δ[1] : SSet.{u}) B) ≫
      (sJoinStdIso 0 1).hom ≫
      stdSimplex.σ (0 : Fin 2))
    (sJoinBif.map (𝟙 A ×ₘ snd (Δ[1] : SSet.{u}) B))

theorem intervalJoinLeft_naturality {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    sJoinBif.map (((Δ[1] : SSet.{u}) ◁ f) ×ₘ g) ≫ intervalJoinLeft A' B' =
      intervalJoinLeft A B ≫ ((Δ[1] : SSet.{u}) ◁ sJoinBif.map (f ×ₘ g)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalJoinLeft, Category.assoc, lift_fst, whiskerLeft_fst]
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
    congr 1
  · simp only [intervalJoinLeft, Category.assoc, lift_snd, lift_snd_assoc, whiskerLeft_snd]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    apply congrArg sJoinBif.map
    exact Prod.ext (by simp) (by simp)

theorem intervalJoinRight_naturality {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    sJoinBif.map (f ×ₘ ((Δ[1] : SSet.{u}) ◁ g)) ≫ intervalJoinRight A' B' =
      intervalJoinRight A B ≫ ((Δ[1] : SSet.{u}) ◁ sJoinBif.map (f ×ₘ g)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalJoinRight, Category.assoc, lift_fst, whiskerLeft_fst]
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
    congr 1
  · simp only [intervalJoinRight, Category.assoc, lift_snd, lift_snd_assoc, whiskerLeft_snd]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    apply congrArg sJoinBif.map
    exact Prod.ext (by simp) (by simp)

theorem intervalJoin_w (A B : SSet.{u}) :
    sJoinBif.map (leftCylinderEndpoint 0 A ×ₘ 𝟙 B) ≫ intervalJoinLeft A B =
      sJoinBif.map (𝟙 A ×ₘ leftCylinderEndpoint 1 B) ≫ intervalJoinRight A B := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalJoinLeft, intervalJoinRight, Category.assoc, lift_fst]
    rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← Category.assoc (sJoinBif.map _), ← CategoryTheory.Functor.map_comp]
    have hL : leftCylinderEndpoint 0 A ≫ fst (Δ[1] : SSet.{u}) A =
        toPt A ≫ stdSimplex.δ (1 : Fin 2) := by
      rw [leftCylinderEndpoint, lift_fst]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply stdSimplex.ext; intro i; rfl
    have hR : leftCylinderEndpoint 1 B ≫ fst (Δ[1] : SSet.{u}) B =
        toPt B ≫ stdSimplex.δ (0 : Fin 2) := by
      rw [leftCylinderEndpoint, lift_fst]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply stdSimplex.ext; intro i; rfl
    have hFacL : (leftCylinderEndpoint 0 A ×ₘ 𝟙 B) ≫ (fst (Δ[1] : SSet.{u}) A ×ₘ toPt B) =
        (toPt A ×ₘ toPt B) ≫ (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      apply Prod.ext
      · change leftCylinderEndpoint 0 A ≫ fst _ _ = toPt A ≫ stdSimplex.δ (1 : Fin 2)
        exact hL
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have hFacR : (𝟙 A ×ₘ leftCylinderEndpoint 1 B) ≫ (toPt A ×ₘ fst (Δ[1] : SSet.{u}) B) =
        (toPt A ×ₘ toPt B) ≫ (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      apply Prod.ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · change leftCylinderEndpoint 1 B ≫ fst _ _ = toPt B ≫ stdSimplex.δ (0 : Fin 2)
        exact hR
    rw [hFacL, hFacR, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      Category.assoc, Category.assoc, Category.assoc]
    congr 1
    apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
    · rw [← Category.assoc, ← Category.assoc,
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
        ← Category.assoc (sJoinInl _ _),
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
        Category.id_comp, Category.assoc, Category.assoc,
        ← Category.assoc (sJoinInl _ _),
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
        ← Category.assoc (sJoinInl _ _),
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    · rw [← Category.assoc, ← Category.assoc,
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        ← Category.assoc (sJoinInr _ _),
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        Category.id_comp, Category.assoc, Category.assoc,
        ← Category.assoc (sJoinInr _ _),
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
        ← Category.assoc (sJoinInr _ _),
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  · simp only [intervalJoinLeft, intervalJoinRight, Category.assoc, lift_snd]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    apply congrArg sJoinBif.map
    apply Prod.ext
    · change leftCylinderEndpoint 0 A ≫ snd _ _ = 𝟙 A ≫ 𝟙 A
      simp [leftCylinderEndpoint]
    · change 𝟙 B ≫ 𝟙 B = leftCylinderEndpoint 1 B ≫ snd _ _
      simp [leftCylinderEndpoint]

theorem leftCylinderEndpoint_zero_simplicialJoin (A B : SSet.{u}) :
    leftCylinderEndpoint 0 (sJoin A B) =
      sJoinBif.map (𝟙 A ×ₘ leftCylinderEndpoint 0 B) ≫ intervalJoinRight A B := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalJoinRight, Category.assoc, lift_fst]
    rw [leftCylinderEndpoint, lift_fst, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    have hR : leftCylinderEndpoint 0 B ≫ fst (Δ[1] : SSet.{u}) B =
        toPt B ≫ stdSimplex.δ (1 : Fin 2) := by
      rw [leftCylinderEndpoint, lift_fst]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply stdSimplex.ext; intro i; rfl
    have hFac : (𝟙 A ×ₘ leftCylinderEndpoint 0 B) ≫ (toPt A ×ₘ fst (Δ[1] : SSet.{u}) B) =
        (toPt A ×ₘ toPt B) ≫ (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      apply Prod.ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · exact hR
    rw [hFac, CategoryTheory.Functor.map_comp, Category.assoc]
    have h0 : sJoinBif.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
          (sJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2) =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
      · rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
          Category.id_comp, ← Category.assoc,
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
      · rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
          Category.assoc, ← Category.assoc (sJoinInr _ _),
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [h0]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  · simp only [intervalJoinRight, Category.assoc, lift_snd]
    rw [leftCylinderEndpoint, lift_snd, ← CategoryTheory.Functor.map_comp]
    have h1 : (𝟙 A ×ₘ leftCylinderEndpoint 0 B) ≫ (𝟙 A ×ₘ snd (Δ[1] : SSet.{u}) B) =
        𝟙 (A, B) := by
      apply Prod.ext
      · exact Category.id_comp _
      · simp [leftCylinderEndpoint]
    rw [h1, CategoryTheory.Functor.map_id]

theorem leftCylinderEndpoint_one_simplicialJoin (A B : SSet.{u}) :
    leftCylinderEndpoint 1 (sJoin A B) =
      sJoinBif.map (leftCylinderEndpoint 1 A ×ₘ 𝟙 B) ≫ intervalJoinLeft A B := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalJoinLeft, Category.assoc, lift_fst]
    rw [leftCylinderEndpoint, lift_fst, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    have hL : leftCylinderEndpoint 1 A ≫ fst (Δ[1] : SSet.{u}) A =
        toPt A ≫ stdSimplex.δ (0 : Fin 2) := by
      rw [leftCylinderEndpoint, lift_fst]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply stdSimplex.ext; intro i; rfl
    have hFac : (leftCylinderEndpoint 1 A ×ₘ 𝟙 B) ≫ (fst (Δ[1] : SSet.{u}) A ×ₘ toPt B) =
        (toPt A ×ₘ toPt B) ≫ (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      apply Prod.ext
      · exact hL
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hFac, CategoryTheory.Functor.map_comp, Category.assoc]
    have h1 : sJoinBif.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (sJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2) =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
      · rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
          Category.assoc, ← Category.assoc (sJoinInl _ _),
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
      · rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
          Category.id_comp, ← Category.assoc,
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [h1]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  · simp only [intervalJoinLeft, Category.assoc, lift_snd]
    rw [leftCylinderEndpoint, lift_snd, ← CategoryTheory.Functor.map_comp]
    have h1 : (leftCylinderEndpoint 1 A ×ₘ 𝟙 B) ≫ (snd (Δ[1] : SSet.{u}) A ×ₘ 𝟙 B) =
        𝟙 (A, B) := by
      apply Prod.ext
      · simp [leftCylinderEndpoint]
      · exact Category.id_comp _
    rw [h1, CategoryTheory.Functor.map_id]

private abbrev cutFin {m : ℕ} (c : Fin (m + 2)) :
    Fin (AugmentedSimplexCategory.vertexCount (WithInitial.of ⦋m⦌) + 1) :=
  c

private theorem cutLeft_eq (m : ℕ) (c : Fin (m + 2)) :
    (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.1 =
      op (AugmentedSimplexCategory.ofVertexCount c.val) :=
  congrArg Prod.fst (LeanFormalizations.Quasicategories.joinCutObject_left (WithInitial.of ⦋m⦌) (cutFin c))

private theorem cutRight_eq (m : ℕ) (c : Fin (m + 2)) :
    (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.2 =
      op (AugmentedSimplexCategory.ofVertexCount (m + 1 - c.val)) :=
  congrArg Prod.snd (LeanFormalizations.Quasicategories.joinCutObject_left (WithInitial.of ⦋m⦌) (cutFin c))

private theorem cutLeft_obj_eq_succ (X : SSet.{u}) (m : ℕ) (c : Fin (m + 2)) {k : ℕ}
    (hc : c.val = k + 1) :
    (tAug.obj X).obj (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.1 = X _⦋k⦌ := by
  rw [cutLeft_eq m c, hc]; rfl

private theorem cutRight_obj_eq_succ (X : SSet.{u}) (m : ℕ) (c : Fin (m + 2)) {k : ℕ}
    (hc : m + 1 - c.val = k + 1) :
    (tAug.obj X).obj (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.2 = X _⦋k⦌ := by
  rw [cutRight_eq m c, hc]; rfl

private theorem cutHom_val (m : ℕ) (c : Fin (m + 2)) (t : Fin (m + 1)) :
    (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
      ((jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.1.unop ⊗
        (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.2.unop)
      (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).hom.unop t).val = t.val := by
  obtain ⟨A, B, e, hmk⟩ := LeanFormalizations.Quasicategories.joinCutObject_eq_mk
    (WithInitial.of ⦋m⦌) (cutFin c)
  have heqToHom : ∀ {X Y : AugmentedSimplexCategory} (h : X = Y)
      (s : Fin (AugmentedSimplexCategory.vertexCount X)),
      (AugmentedSimplexCategory.homOrderHomEquiv X Y (eqToHom h) s).val = s.val := by
    intro X Y h s; subst h; simp
  have hgen : ∀ (j : LeanFormalizations.Quasicategories.JoinIndex (WithInitial.of ⦋m⦌)),
      j = CostructuredArrow.mk (Y := (op A, op B)) (eqToHom e).op →
      (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
        (j.left.1.unop ⊗ j.left.2.unop) j.hom.unop t).val = t.val := by
    intro j hj; subst hj; exact heqToHom e t
  exact hgen _ hmk

private theorem simplicialJoinStdIso_10_sigma1_lt (m k : ℕ)
    (c : Fin (m + 2)) (hc : c.val = k + 1)
    (p : sJoinCutTerms (Δ[1] : SSet.{u}) Δ[0] (op ⦋m⦌) c)
    (i : Fin (m + 1)) (hi : i.val < c.val) :
    (((sJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)).app (op ⦋m⦌)
      (sJoinDegEquiv (Δ[1] : SSet.{u}) Δ[0] (op ⦋m⦌) ⟨c, p⟩)) i =
    (cast (cutLeft_obj_eq_succ (Δ[1] : SSet.{u}) m c hc) p.1 : (Δ[1] : SSet.{u}) _⦋k⦌)
      ⟨i.val, by omega⟩ := by
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_mk]
  change ((stdSimplex.σ (1 : Fin 2)).app (op ⦋m⦌)
    ((LeanFormalizations.Quasicategories.augmentedJoinStdIso.{u} ⦋1⦌ ⦋0⦌).hom.app
      (op (WithInitial.of ⦋m⦌)) _)) i = _
  rw [LeanFormalizations.Quasicategories.augmentedJoinStdIso_apply_index]
  let j := jCutObj (WithInitial.of ⦋m⦌) (cutFin c)
  have hvc : AugmentedSimplexCategory.vertexCount j.left.1.unop = c.val := by
    change AugmentedSimplexCategory.vertexCount (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.1.unop = c.val
    rw [cutLeft_eq m c]; exact AugmentedSimplexCategory.vertexCount_ofVertexCount c.val
  have hL1 : j.left.1.unop = WithInitial.of ⦋k⦌ := by
    change (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.1.unop = _
    rw [cutLeft_eq m c, hc]; rfl
  let fL : j.left.1.unop ⟶ WithInitial.of ⦋1⦌ :=
    ((LeanFormalizations.Quasicategories.terminalAugmentationStdIso ⦋1⦌).hom.app j.left.1 p.1).down
  let fR : j.left.2.unop ⟶ WithInitial.of ⦋0⦌ :=
    ((LeanFormalizations.Quasicategories.terminalAugmentationStdIso ⦋0⦌).hom.app j.left.2 p.2).down
  have hstep1 : (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
        (WithInitial.of ⦋1⦌ ⊗ WithInitial.of ⦋0⦌)
        ((j.hom.unop : WithInitial.of ⦋m⦌ ⟶ j.left.1.unop ⊗ j.left.2.unop) ≫ (fL ⊗ₘ fR))) i) =
      (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        (AugmentedSimplexCategory.homOrderHomEquiv (j.left.1.unop ⊗ j.left.2.unop)
          (WithInitial.of ⦋1⦌ ⊗ WithInitial.of ⦋0⦌) (fL ⊗ₘ fR)
          (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
            (j.left.1.unop ⊗ j.left.2.unop) j.hom.unop i)) :=
    congrArg (fun φ : Fin (m + 1) →o _ ↦ (SimplexCategory.σ (1 : Fin 2)).toOrderHom (φ i))
      (AugmentedSimplexCategory.homOrderHomEquiv_comp
        (X := WithInitial.of ⦋m⦌) (Y := j.left.1.unop ⊗ j.left.2.unop)
        (Z := WithInitial.of ⦋1⦌ ⊗ WithInitial.of ⦋0⦌) j.hom.unop (fL ⊗ₘ fR))
  refine hstep1.trans ?_
  set x := AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
    (j.left.1.unop ⊗ j.left.2.unop) j.hom.unop i
  have hxval : x.val = i.val := cutHom_val m c i
  let x0 : Fin (AugmentedSimplexCategory.vertexCount j.left.1.unop) := ⟨x.val, by rw [hxval, hvc]; exact hi⟩
  have hx_eq : x = AugmentedSimplexCategory.homOrderHomEquiv _ _
      (AugmentedSimplexCategory.inl j.left.1.unop j.left.2.unop) x0 := by
    ext; exact (AugmentedSimplexCategory.homOrderHomEquiv_inl_val j.left.1.unop j.left.2.unop x0).symm
  rw [hx_eq, ← Function.comp_apply (f := AugmentedSimplexCategory.homOrderHomEquiv _ _ (fL ⊗ₘ fR)),
    ← OrderHom.comp_coe, ← AugmentedSimplexCategory.homOrderHomEquiv_comp,
    AugmentedSimplexCategory.inl_comp_tensorHom,
    AugmentedSimplexCategory.homOrderHomEquiv_comp, OrderHom.comp_coe, Function.comp_apply]
  have hσ : ∀ (v : Fin 2),
      (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋1⦌)
          (WithInitial.of ⦋1⦌ ⊗ WithInitial.of ⦋0⦌)
          (AugmentedSimplexCategory.inl (WithInitial.of ⦋1⦌) (WithInitial.of ⦋0⦌)) v) = v := by
    intro v; fin_cases v <;> decide
  refine (hσ _).trans ?_
  have hcast : ∀ (A : AugmentedSimplexCategory) (hA : A = WithInitial.of ⦋k⦌)
      (heq : (tAug.{u}.obj (Δ[1] : SSet.{u})).obj (op A) = (Δ[1] : SSet.{u}) _⦋k⦌)
      (q : (tAug.{u}.obj (Δ[1] : SSet.{u})).obj (op A))
      (idx : Fin (AugmentedSimplexCategory.vertexCount A)) (hidx : idx.val = i.val),
      AugmentedSimplexCategory.homOrderHomEquiv A (WithInitial.of ⦋1⦌)
        ((LeanFormalizations.Quasicategories.terminalAugmentationStdIso ⦋1⦌).hom.app (op A) q).down idx =
      (cast heq q : (Δ[1] : SSet.{u}) _⦋k⦌) ⟨i.val, by omega⟩ := by
    intro A hA heq q idx hidx; subst hA
    have hidx' : idx = ⟨i.val, by omega⟩ := Fin.ext hidx
    exact (congrArg (fun v ↦ AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋k⦌) (WithInitial.of ⦋1⦌)
      ((LeanFormalizations.Quasicategories.terminalAugmentationStdIso ⦋1⦌).hom.app
        (op (WithInitial.of ⦋k⦌)) q).down v) hidx').trans rfl
  exact hcast j.left.1.unop hL1 (cutLeft_obj_eq_succ (Δ[1] : SSet.{u}) m c hc) p.1 x0 hxval

private theorem simplicialJoinStdIso_10_sigma1_ge (m : ℕ)
    (c : Fin (m + 2))
    (p : sJoinCutTerms (Δ[1] : SSet.{u}) Δ[0] (op ⦋m⦌) c)
    (i : Fin (m + 1)) (hi : c.val ≤ i.val) :
    (((sJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)).app (op ⦋m⦌)
      (sJoinDegEquiv (Δ[1] : SSet.{u}) Δ[0] (op ⦋m⦌) ⟨c, p⟩)) i = 1 := by
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_mk]
  change ((stdSimplex.σ (1 : Fin 2)).app (op ⦋m⦌)
    ((LeanFormalizations.Quasicategories.augmentedJoinStdIso.{u} ⦋1⦌ ⦋0⦌).hom.app
      (op (WithInitial.of ⦋m⦌)) _)) i = _
  rw [LeanFormalizations.Quasicategories.augmentedJoinStdIso_apply_index]
  let j := jCutObj (WithInitial.of ⦋m⦌) (cutFin c)
  have hvc : AugmentedSimplexCategory.vertexCount j.left.1.unop = c.val := by
    change AugmentedSimplexCategory.vertexCount (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.1.unop = c.val
    rw [cutLeft_eq m c]; exact AugmentedSimplexCategory.vertexCount_ofVertexCount c.val
  have hvcR : AugmentedSimplexCategory.vertexCount j.left.2.unop = m + 1 - c.val := by
    change AugmentedSimplexCategory.vertexCount (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.2.unop = m + 1 - c.val
    rw [cutRight_eq m c]; exact AugmentedSimplexCategory.vertexCount_ofVertexCount (m + 1 - c.val)
  let fL : j.left.1.unop ⟶ WithInitial.of ⦋1⦌ :=
    ((LeanFormalizations.Quasicategories.terminalAugmentationStdIso ⦋1⦌).hom.app j.left.1 p.1).down
  let fR : j.left.2.unop ⟶ WithInitial.of ⦋0⦌ :=
    ((LeanFormalizations.Quasicategories.terminalAugmentationStdIso ⦋0⦌).hom.app j.left.2 p.2).down
  have hstep1 : (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
        (WithInitial.of ⦋1⦌ ⊗ WithInitial.of ⦋0⦌)
        ((j.hom.unop : WithInitial.of ⦋m⦌ ⟶ j.left.1.unop ⊗ j.left.2.unop) ≫ (fL ⊗ₘ fR))) i) =
      (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        (AugmentedSimplexCategory.homOrderHomEquiv (j.left.1.unop ⊗ j.left.2.unop)
          (WithInitial.of ⦋1⦌ ⊗ WithInitial.of ⦋0⦌) (fL ⊗ₘ fR)
          (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
            (j.left.1.unop ⊗ j.left.2.unop) j.hom.unop i)) :=
    congrArg (fun φ : Fin (m + 1) →o _ ↦ (SimplexCategory.σ (1 : Fin 2)).toOrderHom (φ i))
      (AugmentedSimplexCategory.homOrderHomEquiv_comp
        (X := WithInitial.of ⦋m⦌) (Y := j.left.1.unop ⊗ j.left.2.unop)
        (Z := WithInitial.of ⦋1⦌ ⊗ WithInitial.of ⦋0⦌) j.hom.unop (fL ⊗ₘ fR))
  refine hstep1.trans ?_
  set x := AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
    (j.left.1.unop ⊗ j.left.2.unop) j.hom.unop i
  have hxval : x.val = i.val := cutHom_val m c i
  have hiLt := i.isLt
  let x1 : Fin (AugmentedSimplexCategory.vertexCount j.left.2.unop) :=
    ⟨x.val - AugmentedSimplexCategory.vertexCount j.left.1.unop, by omega⟩
  have hx_eq : x = AugmentedSimplexCategory.homOrderHomEquiv _ _
      (AugmentedSimplexCategory.inr j.left.1.unop j.left.2.unop) x1 := by
    ext
    have hinr := AugmentedSimplexCategory.homOrderHomEquiv_inr_val j.left.1.unop j.left.2.unop x1
    exact (hinr.trans (by dsimp only [x1]; omega)).symm
  rw [hx_eq, ← Function.comp_apply (f := AugmentedSimplexCategory.homOrderHomEquiv _ _ (fL ⊗ₘ fR)),
    ← OrderHom.comp_coe, ← AugmentedSimplexCategory.homOrderHomEquiv_comp,
    AugmentedSimplexCategory.inr_comp_tensorHom,
    AugmentedSimplexCategory.homOrderHomEquiv_comp, OrderHom.comp_coe, Function.comp_apply]
  have hσ : ∀ (v : Fin 1),
      (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋0⦌)
          (WithInitial.of ⦋1⦌ ⊗ WithInitial.of ⦋0⦌)
          (AugmentedSimplexCategory.inr (WithInitial.of ⦋1⦌) (WithInitial.of ⦋0⦌)) v) = 1 := by
    intro v; fin_cases v; decide
  exact hσ _

private theorem simplicialJoinStdIso_01_sigma0_lt (m : ℕ)
    (c : Fin (m + 2))
    (p : sJoinCutTerms (Δ[0] : SSet.{u}) Δ[1] (op ⦋m⦌) c)
    (i : Fin (m + 1)) (hi : i.val < c.val) :
    (((sJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2)).app (op ⦋m⦌)
      (sJoinDegEquiv (Δ[0] : SSet.{u}) Δ[1] (op ⦋m⦌) ⟨c, p⟩)) i = 0 := by
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_mk]
  change ((stdSimplex.σ (0 : Fin 2)).app (op ⦋m⦌)
    ((LeanFormalizations.Quasicategories.augmentedJoinStdIso.{u} ⦋0⦌ ⦋1⦌).hom.app
      (op (WithInitial.of ⦋m⦌)) _)) i = _
  rw [LeanFormalizations.Quasicategories.augmentedJoinStdIso_apply_index]
  let j := jCutObj (WithInitial.of ⦋m⦌) (cutFin c)
  have hvc : AugmentedSimplexCategory.vertexCount j.left.1.unop = c.val := by
    change AugmentedSimplexCategory.vertexCount (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.1.unop = c.val
    rw [cutLeft_eq m c]; exact AugmentedSimplexCategory.vertexCount_ofVertexCount c.val
  let fL : j.left.1.unop ⟶ WithInitial.of ⦋0⦌ :=
    ((LeanFormalizations.Quasicategories.terminalAugmentationStdIso ⦋0⦌).hom.app j.left.1 p.1).down
  let fR : j.left.2.unop ⟶ WithInitial.of ⦋1⦌ :=
    ((LeanFormalizations.Quasicategories.terminalAugmentationStdIso ⦋1⦌).hom.app j.left.2 p.2).down
  have hstep1 : (SimplexCategory.σ (0 : Fin 2)).toOrderHom
      ((AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
        (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌)
        ((j.hom.unop : WithInitial.of ⦋m⦌ ⟶ j.left.1.unop ⊗ j.left.2.unop) ≫ (fL ⊗ₘ fR))) i) =
      (SimplexCategory.σ (0 : Fin 2)).toOrderHom
        (AugmentedSimplexCategory.homOrderHomEquiv (j.left.1.unop ⊗ j.left.2.unop)
          (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌) (fL ⊗ₘ fR)
          (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
            (j.left.1.unop ⊗ j.left.2.unop) j.hom.unop i)) :=
    congrArg (fun φ : Fin (m + 1) →o _ ↦ (SimplexCategory.σ (0 : Fin 2)).toOrderHom (φ i))
      (AugmentedSimplexCategory.homOrderHomEquiv_comp
        (X := WithInitial.of ⦋m⦌) (Y := j.left.1.unop ⊗ j.left.2.unop)
        (Z := WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌) j.hom.unop (fL ⊗ₘ fR))
  refine hstep1.trans ?_
  set x := AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
    (j.left.1.unop ⊗ j.left.2.unop) j.hom.unop i
  have hxval : x.val = i.val := cutHom_val m c i
  let x0 : Fin (AugmentedSimplexCategory.vertexCount j.left.1.unop) := ⟨x.val, by rw [hxval, hvc]; exact hi⟩
  have hx_eq : x = AugmentedSimplexCategory.homOrderHomEquiv _ _
      (AugmentedSimplexCategory.inl j.left.1.unop j.left.2.unop) x0 := by
    ext; exact (AugmentedSimplexCategory.homOrderHomEquiv_inl_val _ _ x0).symm
  rw [hx_eq, ← Function.comp_apply (f := AugmentedSimplexCategory.homOrderHomEquiv _ _ (fL ⊗ₘ fR)),
    ← OrderHom.comp_coe, ← AugmentedSimplexCategory.homOrderHomEquiv_comp,
    AugmentedSimplexCategory.inl_comp_tensorHom,
    AugmentedSimplexCategory.homOrderHomEquiv_comp, OrderHom.comp_coe, Function.comp_apply]
  have hσ : ∀ (v : Fin 1),
      (SimplexCategory.σ (0 : Fin 2)).toOrderHom
        (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋0⦌)
          (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌)
          (AugmentedSimplexCategory.inl (WithInitial.of ⦋0⦌) (WithInitial.of ⦋1⦌)) v) = 0 := by
    intro v; fin_cases v; decide
  exact hσ _

private theorem simplicialJoinStdIso_01_sigma0_ge (m k : ℕ)
    (c : Fin (m + 2)) (hc : m + 1 - c.val = k + 1)
    (p : sJoinCutTerms (Δ[0] : SSet.{u}) Δ[1] (op ⦋m⦌) c)
    (i : Fin (m + 1)) (hi : c.val ≤ i.val) :
    (((sJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2)).app (op ⦋m⦌)
      (sJoinDegEquiv (Δ[0] : SSet.{u}) Δ[1] (op ⦋m⦌) ⟨c, p⟩)) i =
    (cast (cutRight_obj_eq_succ (Δ[1] : SSet.{u}) m c hc) p.2 : (Δ[1] : SSet.{u}) _⦋k⦌)
      ⟨i.val - c.val, by have := i.isLt; omega⟩ := by
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_mk]
  change ((stdSimplex.σ (0 : Fin 2)).app (op ⦋m⦌)
    ((LeanFormalizations.Quasicategories.augmentedJoinStdIso.{u} ⦋0⦌ ⦋1⦌).hom.app
      (op (WithInitial.of ⦋m⦌)) _)) i = _
  rw [LeanFormalizations.Quasicategories.augmentedJoinStdIso_apply_index]
  let j := jCutObj (WithInitial.of ⦋m⦌) (cutFin c)
  have hvc : AugmentedSimplexCategory.vertexCount j.left.1.unop = c.val := by
    change AugmentedSimplexCategory.vertexCount (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.1.unop = c.val
    rw [cutLeft_eq m c]; exact AugmentedSimplexCategory.vertexCount_ofVertexCount c.val
  have hvcR : AugmentedSimplexCategory.vertexCount j.left.2.unop = m + 1 - c.val := by
    change AugmentedSimplexCategory.vertexCount (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.2.unop = m + 1 - c.val
    rw [cutRight_eq m c]; exact AugmentedSimplexCategory.vertexCount_ofVertexCount (m + 1 - c.val)
  have hR1 : j.left.2.unop = WithInitial.of ⦋k⦌ := by
    change (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.2.unop = _
    rw [cutRight_eq m c, hc]; rfl
  let fL : j.left.1.unop ⟶ WithInitial.of ⦋0⦌ :=
    ((LeanFormalizations.Quasicategories.terminalAugmentationStdIso ⦋0⦌).hom.app j.left.1 p.1).down
  let fR : j.left.2.unop ⟶ WithInitial.of ⦋1⦌ :=
    ((LeanFormalizations.Quasicategories.terminalAugmentationStdIso ⦋1⦌).hom.app j.left.2 p.2).down
  have hstep1 : (SimplexCategory.σ (0 : Fin 2)).toOrderHom
      ((AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
        (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌)
        ((j.hom.unop : WithInitial.of ⦋m⦌ ⟶ j.left.1.unop ⊗ j.left.2.unop) ≫ (fL ⊗ₘ fR))) i) =
      (SimplexCategory.σ (0 : Fin 2)).toOrderHom
        (AugmentedSimplexCategory.homOrderHomEquiv (j.left.1.unop ⊗ j.left.2.unop)
          (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌) (fL ⊗ₘ fR)
          (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
            (j.left.1.unop ⊗ j.left.2.unop) j.hom.unop i)) :=
    congrArg (fun φ : Fin (m + 1) →o _ ↦ (SimplexCategory.σ (0 : Fin 2)).toOrderHom (φ i))
      (AugmentedSimplexCategory.homOrderHomEquiv_comp
        (X := WithInitial.of ⦋m⦌) (Y := j.left.1.unop ⊗ j.left.2.unop)
        (Z := WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌) j.hom.unop (fL ⊗ₘ fR))
  refine hstep1.trans ?_
  set x := AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋m⦌)
    (j.left.1.unop ⊗ j.left.2.unop) j.hom.unop i
  have hxval : x.val = i.val := cutHom_val m c i
  have hiLt := i.isLt
  let x1 : Fin (AugmentedSimplexCategory.vertexCount j.left.2.unop) :=
    ⟨x.val - AugmentedSimplexCategory.vertexCount j.left.1.unop, by omega⟩
  have hx_eq : x = AugmentedSimplexCategory.homOrderHomEquiv _ _
      (AugmentedSimplexCategory.inr j.left.1.unop j.left.2.unop) x1 := by
    ext
    have hinr := AugmentedSimplexCategory.homOrderHomEquiv_inr_val j.left.1.unop j.left.2.unop x1
    exact (hinr.trans (by dsimp only [x1]; omega)).symm
  rw [hx_eq, ← Function.comp_apply (f := AugmentedSimplexCategory.homOrderHomEquiv _ _ (fL ⊗ₘ fR)),
    ← OrderHom.comp_coe, ← AugmentedSimplexCategory.homOrderHomEquiv_comp,
    AugmentedSimplexCategory.inr_comp_tensorHom,
    AugmentedSimplexCategory.homOrderHomEquiv_comp, OrderHom.comp_coe, Function.comp_apply]
  have hσ : ∀ (v : Fin 2),
      (SimplexCategory.σ (0 : Fin 2)).toOrderHom
        (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋1⦌)
          (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌)
          (AugmentedSimplexCategory.inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋1⦌)) v) = v := by
    intro v; fin_cases v <;> decide
  refine (hσ _).trans ?_
  have hcast : ∀ (B : AugmentedSimplexCategory) (hB : B = WithInitial.of ⦋k⦌)
      (heq : (tAug.{u}.obj (Δ[1] : SSet.{u})).obj (op B) = (Δ[1] : SSet.{u}) _⦋k⦌)
      (q : (tAug.{u}.obj (Δ[1] : SSet.{u})).obj (op B))
      (idx : Fin (AugmentedSimplexCategory.vertexCount B)) (hidx : idx.val = i.val - c.val),
      AugmentedSimplexCategory.homOrderHomEquiv B (WithInitial.of ⦋1⦌)
        ((LeanFormalizations.Quasicategories.terminalAugmentationStdIso ⦋1⦌).hom.app (op B) q).down idx =
      (cast heq q : (Δ[1] : SSet.{u}) _⦋k⦌) ⟨i.val - c.val, by omega⟩ := by
    intro B hB heq q idx hidx; subst hB
    have hidx' : idx = ⟨i.val - c.val, by omega⟩ := Fin.ext hidx
    exact (congrArg (fun v ↦ AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋k⦌) (WithInitial.of ⦋1⦌)
      ((LeanFormalizations.Quasicategories.terminalAugmentationStdIso ⦋1⦌).hom.app
        (op (WithInitial.of ⦋k⦌)) q).down v) hidx').trans rfl
  exact hcast j.left.2.unop hR1 (cutRight_obj_eq_succ (Δ[1] : SSet.{u}) m c hc) p.2 x1
    (by dsimp only [x1]; rw [hxval, hvc])

private theorem isPushout_types_of_jointly_surjective {S X Y Z : Type u}
    {f : S ⟶ X} {g : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    (w : f ≫ i = g ≫ j)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hsurj : ∀ z : Z, (∃ x : X, i x = z) ∨ (∃ y : Y, j y = z))
    (hpb : ∀ (x : X) (y : Y), i x = j y → ∃ s : S, f s = x ∧ g s = y) :
    IsPushout f g i j := by
  classical
  refine IsPushout.of_isColimit (c := PushoutCocone.mk i j w) ?_
  refine PushoutCocone.IsColimit.mk w (fun s ↦ TypeCat.ofHom fun z ↦
      if h : ∃ x : X, i x = z then s.inl h.choose
      else s.inr ((hsurj z).resolve_left h).choose) ?_ ?_ ?_
  · intro s; ext x
    change (if h : ∃ x' : X, i x' = i x then s.inl h.choose else _) = s.inl x
    have hex : ∃ x' : X, i x' = i x := ⟨x, rfl⟩
    rw [dite_eq_left hex, hi hex.choose_spec]
  · intro s; ext y
    change (if h : ∃ x : X, i x = j y then s.inl h.choose else _) = s.inr y
    split_ifs with hex
    · obtain ⟨u, hu1, hu2⟩ := hpb hex.choose y hex.choose_spec
      rw [← hu1, ← hu2]
      exact ConcreteCategory.congr_hom s.condition u
    · rw [hj ((hsurj (j y)).resolve_left hex).choose_spec]
  · intro s m hml hmr; ext z
    change m z = if h : ∃ x : X, i x = z then s.inl h.choose else _
    split_ifs with hex
    · calc m z = m (i hex.choose) := congrArg m hex.choose_spec.symm
        _ = s.inl hex.choose := ConcreteCategory.congr_hom hml hex.choose
    · calc m z = m (j ((hsurj z).resolve_left hex).choose) :=
            congrArg m ((hsurj z).resolve_left hex).choose_spec.symm
        _ = s.inr ((hsurj z).resolve_left hex).choose :=
            ConcreteCategory.congr_hom hmr ((hsurj z).resolve_left hex).choose

/-- For any simplicial sets `A` and `B`, `Δ¹ ⊗ (A ⋆ B)` is the exact pushout of
`(Δ¹ ⊗ A) ⋆ B` and `A ⋆ (Δ¹ ⊗ B)` along `A ⋆ B`. -/
theorem intervalProdJoin_isPushout (A B : SSet.{u}) :
    IsPushout
      (sJoinBif.map (leftCylinderEndpoint 0 A ×ₘ 𝟙 B))
      (sJoinBif.map (𝟙 A ×ₘ leftCylinderEndpoint 1 B))
      (intervalJoinLeft A B) (intervalJoinRight A B) := by
  have hDeg : ∀ (m : ℕ), IsPushout
      ((sJoinBif.map (leftCylinderEndpoint 0 A ×ₘ 𝟙 B)).app (op ⦋m⦌))
      ((sJoinBif.map (𝟙 A ×ₘ leftCylinderEndpoint 1 B)).app (op ⦋m⦌))
      ((intervalJoinLeft A B).app (op ⦋m⦌))
      ((intervalJoinRight A B).app (op ⦋m⦌)) := fun m ↦ by
    let eAB := sJoinDegEquiv A B (op ⦋m⦌)
    let eL := sJoinDegEquiv ((Δ[1] : SSet.{u}) ⊗ A) B (op ⦋m⦌)
    let eR := sJoinDegEquiv A ((Δ[1] : SSet.{u}) ⊗ B) (op ⦋m⦌)
    have htAug_id : ∀ {X : SSet.{u}} {d' : AugmentedSimplexCategoryᵒᵖ} (x : (tAug.obj X).obj d'),
        (tAug.map (𝟙 X)).app d' x = x := by
      intro X d' x; rw [CategoryTheory.Functor.map_id]; rfl
    have hLeftSnd : ∀ (c : Fin (m + 2))
        (p : sJoinCutTerms ((Δ[1] : SSet.{u}) ⊗ A) B (op ⦋m⦌) c),
        ((intervalJoinLeft A B).app (op ⦋m⦌) (eL ⟨c, p⟩)).2 =
          eAB ⟨c, ((tAug.map (snd (Δ[1] : SSet.{u}) A)).app _ p.1, p.2)⟩ := by
      intro c p
      change (sJoinBif.map (snd (Δ[1] : SSet.{u}) A ×ₘ 𝟙 B)).app (op ⦋m⦌) (eL ⟨c, p⟩) = _
      rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map]
      exact congrArg (fun x ↦ eAB ⟨c, ((tAug.map (snd (Δ[1] : SSet.{u}) A)).app _ p.1, x)⟩) (htAug_id p.2)
    have hLeftFst_lt : ∀ (c : Fin (m + 2)) {k : ℕ} (hc : c.val = k + 1)
        (p : sJoinCutTerms ((Δ[1] : SSet.{u}) ⊗ A) B (op ⦋m⦌) c)
        (i : Fin (m + 1)) (hi : i.val < c.val),
        ((intervalJoinLeft A B).app (op ⦋m⦌) (eL ⟨c, p⟩)).1 i =
          ((cast (cutLeft_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ A) m c hc) p.1 :
            ((Δ[1] : SSet.{u}) ⊗ A) _⦋k⦌).1) ⟨i.val, by omega⟩ := by
      intro c k hc p i hi
      change (((sJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)).app (op ⦋m⦌)
        ((sJoinBif.map (fst (Δ[1] : SSet.{u}) A ×ₘ toPt B)).app (op ⦋m⦌) (eL ⟨c, p⟩))) i = _
      rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map,
        simplicialJoinStdIso_10_sigma1_lt m k c hc _ i hi]
      have hcast : ∀ (X : AugmentedSimplexCategory) (hX : X = WithInitial.of ⦋k⦌)
          (h1 : (tAug.{u}.obj (Δ[1] : SSet.{u})).obj (op X) = (Δ[1] : SSet.{u}) _⦋k⦌)
          (h2 : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ A)).obj (op X) = ((Δ[1] : SSet.{u}) ⊗ A) _⦋k⦌)
          (q : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ A)).obj (op X)),
          (cast h1 ((tAug.map (fst (Δ[1] : SSet.{u}) A)).app (op X) q) :
            (Δ[1] : SSet.{u}) _⦋k⦌) =
          (cast h2 q : ((Δ[1] : SSet.{u}) ⊗ A) _⦋k⦌).1 := by
        intro X hX h1 h2 q; subst hX; rfl
      have hX : (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.1.unop = WithInitial.of ⦋k⦌ := by
        rw [cutLeft_eq m c, hc]; rfl
      exact congrArg (fun α ↦ α ⟨i.val, by omega⟩)
        (hcast _ hX (cutLeft_obj_eq_succ (Δ[1] : SSet.{u}) m c hc)
          (cutLeft_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ A) m c hc) p.1)
    have hLeftFst_ge : ∀ (c : Fin (m + 2))
        (p : sJoinCutTerms ((Δ[1] : SSet.{u}) ⊗ A) B (op ⦋m⦌) c)
        (i : Fin (m + 1)) (hi : c.val ≤ i.val),
        ((intervalJoinLeft A B).app (op ⦋m⦌) (eL ⟨c, p⟩)).1 i = 1 := by
      intro c p i hi
      change (((sJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)).app (op ⦋m⦌)
        ((sJoinBif.map (fst (Δ[1] : SSet.{u}) A ×ₘ toPt B)).app (op ⦋m⦌) (eL ⟨c, p⟩))) i = _
      rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map]
      exact simplicialJoinStdIso_10_sigma1_ge m c _ i hi
    have hRightSnd : ∀ (c : Fin (m + 2))
        (p : sJoinCutTerms A ((Δ[1] : SSet.{u}) ⊗ B) (op ⦋m⦌) c),
        ((intervalJoinRight A B).app (op ⦋m⦌) (eR ⟨c, p⟩)).2 =
          eAB ⟨c, (p.1, (tAug.map (snd (Δ[1] : SSet.{u}) B)).app _ p.2)⟩ := by
      intro c p
      change (sJoinBif.map (𝟙 A ×ₘ snd (Δ[1] : SSet.{u}) B)).app (op ⦋m⦌) (eR ⟨c, p⟩) = _
      rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map]
      exact congrArg (fun x ↦ eAB ⟨c, (x, (tAug.map (snd (Δ[1] : SSet.{u}) B)).app _ p.2)⟩) (htAug_id p.1)
    have hRightFst_lt : ∀ (c : Fin (m + 2))
        (p : sJoinCutTerms A ((Δ[1] : SSet.{u}) ⊗ B) (op ⦋m⦌) c)
        (i : Fin (m + 1)) (hi : i.val < c.val),
        ((intervalJoinRight A B).app (op ⦋m⦌) (eR ⟨c, p⟩)).1 i = 0 := by
      intro c p i hi
      change (((sJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2)).app (op ⦋m⦌)
        ((sJoinBif.map (toPt A ×ₘ fst (Δ[1] : SSet.{u}) B)).app (op ⦋m⦌) (eR ⟨c, p⟩))) i = _
      rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map]
      exact simplicialJoinStdIso_01_sigma0_lt m c _ i hi
    have hRightFst_ge : ∀ (c : Fin (m + 2)) {k : ℕ} (hc : m + 1 - c.val = k + 1)
        (p : sJoinCutTerms A ((Δ[1] : SSet.{u}) ⊗ B) (op ⦋m⦌) c)
        (i : Fin (m + 1)) (hi : c.val ≤ i.val),
        ((intervalJoinRight A B).app (op ⦋m⦌) (eR ⟨c, p⟩)).1 i =
          ((cast (cutRight_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ B) m c hc) p.2 :
            ((Δ[1] : SSet.{u}) ⊗ B) _⦋k⦌).1) ⟨i.val - c.val, by have := i.isLt; omega⟩ := by
      intro c k hc p i hi
      change (((sJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2)).app (op ⦋m⦌)
        ((sJoinBif.map (toPt A ×ₘ fst (Δ[1] : SSet.{u}) B)).app (op ⦋m⦌) (eR ⟨c, p⟩))) i = _
      rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map,
        simplicialJoinStdIso_01_sigma0_ge m k c hc _ i hi]
      have hcast : ∀ (X : AugmentedSimplexCategory) (hX : X = WithInitial.of ⦋k⦌)
          (h1 : (tAug.{u}.obj (Δ[1] : SSet.{u})).obj (op X) = (Δ[1] : SSet.{u}) _⦋k⦌)
          (h2 : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ B)).obj (op X) = ((Δ[1] : SSet.{u}) ⊗ B) _⦋k⦌)
          (q : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ B)).obj (op X)),
          (cast h1 ((tAug.map (fst (Δ[1] : SSet.{u}) B)).app (op X) q) :
            (Δ[1] : SSet.{u}) _⦋k⦌) =
          (cast h2 q : ((Δ[1] : SSet.{u}) ⊗ B) _⦋k⦌).1 := by
        intro X hX h1 h2 q; subst hX; rfl
      have hX : (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.2.unop = WithInitial.of ⦋k⦌ := by
        rw [cutRight_eq m c, hc]; rfl
      exact congrArg (fun α ↦ α ⟨i.val - c.val, by have := i.isLt; omega⟩)
        (hcast _ hX (cutRight_obj_eq_succ (Δ[1] : SSet.{u}) m c hc)
          (cutRight_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ B) m c hc) p.2)
    refine isPushout_types_of_jointly_surjective
      (NatTrans.congr_app (intervalJoin_w A B) (op ⦋m⦌)) ?_ ?_ ?_ ?_
    · -- Injectivity of `intervalJoinLeft`:
      intro x₁ x₂ hx
      obtain ⟨⟨c₁, p₁⟩, rfl⟩ := eL.surjective x₁
      obtain ⟨⟨c₂, p₂⟩, rfl⟩ := eL.surjective x₂
      have h2 := congrArg Prod.snd hx
      rw [hLeftSnd c₁ p₁, hLeftSnd c₂ p₂] at h2
      have hsig := eAB.injective h2
      have hc : c₁ = c₂ := congrArg Sigma.fst hsig
      subst hc
      have hp : ((tAug.map (snd (Δ[1] : SSet.{u}) A)).app _ p₁.1, p₁.2) =
          ((tAug.map (snd (Δ[1] : SSet.{u}) A)).app _ p₂.1, p₂.2) :=
        eq_of_heq (Sigma.ext_iff.1 hsig).2
      apply congrArg eL
      refine congrArg (Sigma.mk c₁) (Prod.ext ?_ (Prod.mk.inj hp).2)
      cases hc : c₁.val with
      | zero =>
        have hunit : ∀ (X : AugmentedSimplexCategory) (hX : X = .star)
            (a b : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ A)).obj (op X)),
            a = b := by intro X hX a b; subst hX; change PUnit.{u + 1} at a b; exact Subsingleton.elim a b
        exact hunit _ (by change (jCutObj (WithInitial.of ⦋m⦌) (cutFin c₁)).left.1.unop = _; rw [cutLeft_eq m c₁, hc]; rfl) p₁.1 p₂.1
      | succ k =>
        have h1 := congrArg Prod.fst hx
        have hX : (jCutObj (WithInitial.of ⦋m⦌) (cutFin c₁)).left.1.unop = WithInitial.of ⦋k⦌ := by
          rw [cutLeft_eq m c₁, hc]; rfl
        have heq_of_cast : ∀ (X : AugmentedSimplexCategory) (hX : X = WithInitial.of ⦋k⦌)
            (heq : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ A)).obj (op X) = ((Δ[1] : SSet.{u}) ⊗ A) _⦋k⦌)
            (q₁ q₂ : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ A)).obj (op X)),
            (cast heq q₁ : ((Δ[1] : SSet.{u}) ⊗ A) _⦋k⦌).1 =
              (cast heq q₂ : ((Δ[1] : SSet.{u}) ⊗ A) _⦋k⦌).1 →
            (tAug.map (snd (Δ[1] : SSet.{u}) A)).app (op X) q₁ =
              (tAug.map (snd (Δ[1] : SSet.{u}) A)).app (op X) q₂ →
            q₁ = q₂ := by
          intro X hX heq q₁ q₂ hf hs; subst hX; exact Prod.ext hf hs
        refine heq_of_cast _ hX (cutLeft_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ A) m c₁ hc)
          p₁.1 p₂.1 ?_ (congrArg Prod.fst hp)
        apply stdSimplex.ext; intro t
        have hcLt : c₁.val < m + 2 := c₁.isLt; have htLt := t.isLt
        let i : Fin (m + 1) := ⟨t.val, by omega⟩
        have hi := congrArg (fun α : (Δ[1] : SSet.{u}) _⦋m⦌ ↦ α i) h1
        rw [hLeftFst_lt c₁ hc p₁ i (by dsimp only [i]; omega),
          hLeftFst_lt c₁ hc p₂ i (by dsimp only [i]; omega)] at hi
        exact hi
    · -- Injectivity of `intervalJoinRight`:
      intro y₁ y₂ hy
      obtain ⟨⟨c₁, p₁⟩, rfl⟩ := eR.surjective y₁
      obtain ⟨⟨c₂, p₂⟩, rfl⟩ := eR.surjective y₂
      have h2 := congrArg Prod.snd hy
      rw [hRightSnd c₁ p₁, hRightSnd c₂ p₂] at h2
      have hsig := eAB.injective h2
      have hc : c₁ = c₂ := congrArg Sigma.fst hsig
      subst hc
      have hp : (p₁.1, (tAug.map (snd (Δ[1] : SSet.{u}) B)).app _ p₁.2) =
          (p₂.1, (tAug.map (snd (Δ[1] : SSet.{u}) B)).app _ p₂.2) :=
        eq_of_heq (Sigma.ext_iff.1 hsig).2
      apply congrArg eR
      refine congrArg (Sigma.mk c₁) (Prod.ext (Prod.mk.inj hp).1 ?_)
      cases hc : m + 1 - c₁.val with
      | zero =>
        have hunit : ∀ (X : AugmentedSimplexCategory) (hX : X = .star)
            (a b : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ B)).obj (op X)),
            a = b := by intro X hX a b; subst hX; change PUnit.{u + 1} at a b; exact Subsingleton.elim a b
        exact hunit _ (by change (jCutObj (WithInitial.of ⦋m⦌) (cutFin c₁)).left.2.unop = _; rw [cutRight_eq m c₁, hc]; rfl) p₁.2 p₂.2
      | succ k =>
        have h1 := congrArg Prod.fst hy
        have hX : (jCutObj (WithInitial.of ⦋m⦌) (cutFin c₁)).left.2.unop = WithInitial.of ⦋k⦌ := by
          rw [cutRight_eq m c₁, hc]; rfl
        have heq_of_cast : ∀ (X : AugmentedSimplexCategory) (hX : X = WithInitial.of ⦋k⦌)
            (heq : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ B)).obj (op X) = ((Δ[1] : SSet.{u}) ⊗ B) _⦋k⦌)
            (q₁ q₂ : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ B)).obj (op X)),
            (cast heq q₁ : ((Δ[1] : SSet.{u}) ⊗ B) _⦋k⦌).1 =
              (cast heq q₂ : ((Δ[1] : SSet.{u}) ⊗ B) _⦋k⦌).1 →
            (tAug.map (snd (Δ[1] : SSet.{u}) B)).app (op X) q₁ =
              (tAug.map (snd (Δ[1] : SSet.{u}) B)).app (op X) q₂ →
            q₁ = q₂ := by
          intro X hX heq q₁ q₂ hf hs; subst hX; exact Prod.ext hf hs
        refine heq_of_cast _ hX (cutRight_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ B) m c₁ hc)
          p₁.2 p₂.2 ?_ (congrArg Prod.snd hp)
        apply stdSimplex.ext; intro t
        have hcLt : c₁.val < m + 2 := c₁.isLt; have htLt := t.isLt
        let i : Fin (m + 1) := ⟨c₁.val + t.val, by omega⟩
        have hi := congrArg (fun α : (Δ[1] : SSet.{u}) _⦋m⦌ ↦ α i) h1
        rw [hRightFst_ge c₁ hc p₁ i (by dsimp only [i]; omega),
          hRightFst_ge c₁ hc p₂ i (by dsimp only [i]; omega)] at hi
        have hsub : (⟨i.val - c₁.val, by omega⟩ : Fin (k + 1)) = t := Fin.ext (by dsimp only [i]; omega)
        simpa only [hsub] using hi
    · -- Joint surjectivity:
      rintro ⟨γ, z⟩
      obtain ⟨⟨c, ⟨aL, bR⟩⟩, rfl⟩ := eAB.surjective z
      by_cases h0 : ∀ i : Fin (m + 1), i.val < c.val → γ i = 0
      · right
        cases hc : m + 1 - c.val with
        | zero =>
          have hX : (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.2.unop = .star := by
            rw [cutRight_eq m c, hc]; rfl
          let bR' : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ B)).obj
              (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.2 :=
            cast (by rw [cutRight_eq m c, hc]; rfl) PUnit.unit
          refine ⟨eR ⟨c, (aL, bR')⟩, Prod.ext ?_ ?_⟩
          · apply stdSimplex.ext; intro i
            have hiLt := i.isLt
            rw [hRightFst_lt c (aL, bR') i (by omega)]
            exact (h0 i (by omega)).symm
          · rw [hRightSnd c (aL, bR')]
            apply congrArg eAB
            refine congrArg (Sigma.mk c) (Prod.ext rfl ?_)
            have hunit : ∀ (X : AugmentedSimplexCategory) (hX : X = .star)
                (u v : (tAug.{u}.obj B).obj (op X)), u = v := by
              intro X hX u v; subst hX; change PUnit.{u + 1} at u v; exact Subsingleton.elim u v
            exact hunit _ hX _ bR
        | succ k =>
          have hcLt : c.val < m + 2 := c.isLt
          let γR : (Δ[1] : SSet.{u}) _⦋k⦌ := SSet.stdSimplex.objMk
            ⟨fun t ↦ γ ⟨c.val + t.val, by have : t.val < k + 1 := t.isLt; omega⟩, fun t₁ t₂ ht ↦
              (SSet.stdSimplex.asOrderHom γ).monotone
                (by change c.val + t₁.val ≤ c.val + t₂.val; omega)⟩
          let bR_raw : B _⦋k⦌ := cast (cutRight_obj_eq_succ B m c hc) bR
          let bR' : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ B)).obj
              (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.2 :=
            cast (cutRight_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ B) m c hc).symm (γR, bR_raw)
          refine ⟨eR ⟨c, (aL, bR')⟩, Prod.ext ?_ ?_⟩
          · apply stdSimplex.ext; intro i
            by_cases hi : i.val < c.val
            · rw [hRightFst_lt c (aL, bR') i hi]; exact (h0 i hi).symm
            · rw [hRightFst_ge c hc (aL, bR') i (by omega)]
              have hcast : (cast (cutRight_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ B) m c hc) bR' :
                  ((Δ[1] : SSet.{u}) ⊗ B) _⦋k⦌) = (γR, bR_raw) := by
                dsimp only [bR']; exact cast_cast _ _ _
              rw [hcast]
              change γ ⟨c.val + (i.val - c.val), _⟩ = γ i
              congr 1; apply Fin.ext; dsimp only; omega
          · rw [hRightSnd c (aL, bR')]
            apply congrArg eAB
            refine congrArg (Sigma.mk c) (Prod.ext rfl ?_)
            have hX : (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.2.unop = WithInitial.of ⦋k⦌ := by
              rw [cutRight_eq m c, hc]; rfl
            have hsnd : ∀ (X : AugmentedSimplexCategory) (hX : X = WithInitial.of ⦋k⦌)
                (hB : (tAug.{u}.obj B).obj (op X) = B _⦋k⦌)
                (hPB : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ B)).obj (op X) = ((Δ[1] : SSet.{u}) ⊗ B) _⦋k⦌)
                (u : (tAug.{u}.obj B).obj (op X)),
                (tAug.map (snd (Δ[1] : SSet.{u}) B)).app (op X)
                  (cast hPB.symm (γR, (cast hB u : B _⦋k⦌))) = u := by
              intro X hX hB hPB u; subst hX; rfl
            exact hsnd _ hX (cutRight_obj_eq_succ B m c hc)
              (cutRight_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ B) m c hc) bR
      · left
        push Not at h0
        obtain ⟨i₀, hi₀_lt, hi₀_ne⟩ := h0
        have h1 : ∀ i : Fin (m + 1), c.val ≤ i.val → γ i = 1 := by
          intro i hi
          have hγ0 : γ i₀ = 1 := by
            have hlt : (γ i₀).val < 2 := (γ i₀).isLt
            have hne : (γ i₀).val ≠ 0 := fun hz ↦ hi₀_ne (Fin.ext hz)
            exact Fin.ext (show (γ i₀).val = 1 by omega)
          have hle : γ i₀ ≤ γ i :=
            (SSet.stdSimplex.asOrderHom γ).monotone (show i₀ ≤ i from by change i₀.val ≤ i.val; omega)
          rw [hγ0] at hle
          exact le_antisymm (Fin.le_last _) hle
        cases hc : c.val with
        | zero => omega
        | succ k =>
          have hcLt : c.val < m + 2 := c.isLt
          let γL : (Δ[1] : SSet.{u}) _⦋k⦌ := SSet.stdSimplex.objMk
            ⟨fun t ↦ γ ⟨t.val, by have : t.val < k + 1 := t.isLt; omega⟩, fun t₁ t₂ ht ↦
              (SSet.stdSimplex.asOrderHom γ).monotone (by change t₁.val ≤ t₂.val; omega)⟩
          let aL_raw : A _⦋k⦌ := cast (cutLeft_obj_eq_succ A m c hc) aL
          let aL' : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ A)).obj
              (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.1 :=
            cast (cutLeft_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ A) m c hc).symm (γL, aL_raw)
          refine ⟨eL ⟨c, (aL', bR)⟩, Prod.ext ?_ ?_⟩
          · apply stdSimplex.ext; intro i
            by_cases hi : i.val < c.val
            · rw [hLeftFst_lt c hc (aL', bR) i hi]
              have hcast : (cast (cutLeft_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ A) m c hc) aL' :
                  ((Δ[1] : SSet.{u}) ⊗ A) _⦋k⦌) = (γL, aL_raw) := by
                dsimp only [aL']; exact cast_cast _ _ _
              rw [hcast]; rfl
            · rw [hLeftFst_ge c (aL', bR) i (by omega)]; exact (h1 i (by omega)).symm
          · rw [hLeftSnd c (aL', bR)]
            apply congrArg eAB
            refine congrArg (Sigma.mk c) (Prod.ext ?_ rfl)
            have hX : (jCutObj (WithInitial.of ⦋m⦌) (cutFin c)).left.1.unop = WithInitial.of ⦋k⦌ := by
              rw [cutLeft_eq m c, hc]; rfl
            have hsnd : ∀ (X : AugmentedSimplexCategory) (hX : X = WithInitial.of ⦋k⦌)
                (hA : (tAug.{u}.obj A).obj (op X) = A _⦋k⦌)
                (hPA : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ A)).obj (op X) = ((Δ[1] : SSet.{u}) ⊗ A) _⦋k⦌)
                (u : (tAug.{u}.obj A).obj (op X)),
                (tAug.map (snd (Δ[1] : SSet.{u}) A)).app (op X)
                  (cast hPA.symm (γL, (cast hA u : A _⦋k⦌))) = u := by
              intro X hX hA hPA u; subst hX; rfl
            exact hsnd _ hX (cutLeft_obj_eq_succ A m c hc)
              (cutLeft_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ A) m c hc) aL
    · -- Overlap = image of `A ⋆ B`:
      intro x y hxy
      obtain ⟨⟨c₁, p₁⟩, rfl⟩ := eL.surjective x
      obtain ⟨⟨c₂, p₂⟩, rfl⟩ := eR.surjective y
      have h2 := congrArg Prod.snd hxy
      rw [hLeftSnd c₁ p₁, hRightSnd c₂ p₂] at h2
      have hsig := eAB.injective h2
      have hc : c₁ = c₂ := congrArg Sigma.fst hsig
      subst hc
      have hp : ((tAug.map (snd (Δ[1] : SSet.{u}) A)).app _ p₁.1, p₁.2) =
          (p₂.1, (tAug.map (snd (Δ[1] : SSet.{u}) B)).app _ p₂.2) :=
        eq_of_heq (Sigma.ext_iff.1 hsig).2
      have h1 := congrArg Prod.fst hxy
      refine ⟨eAB ⟨c₁, ((tAug.map (snd (Δ[1] : SSet.{u}) A)).app _ p₁.1, p₁.2)⟩, ?_, ?_⟩
      · rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map]
        apply congrArg eL
        refine congrArg (Sigma.mk c₁) (Prod.ext ?_ (htAug_id p₁.2))
        cases hc : c₁.val with
        | zero =>
          have hunit : ∀ (X : AugmentedSimplexCategory) (hX : X = .star)
              (a b : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ A)).obj (op X)), a = b := by
            intro X hX a b; subst hX; change PUnit.{u + 1} at a b; exact Subsingleton.elim a b
          exact hunit _ (by change (jCutObj (WithInitial.of ⦋m⦌) (cutFin c₁)).left.1.unop = _; rw [cutLeft_eq m c₁, hc]; rfl) _ p₁.1
        | succ k =>
          have hX : (jCutObj (WithInitial.of ⦋m⦌) (cutFin c₁)).left.1.unop = WithInitial.of ⦋k⦌ := by
            rw [cutLeft_eq m c₁, hc]; rfl
          have hcheck : ∀ (X : AugmentedSimplexCategory) (hX : X = WithInitial.of ⦋k⦌)
              (heq : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ A)).obj (op X) = ((Δ[1] : SSet.{u}) ⊗ A) _⦋k⦌)
              (q : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ A)).obj (op X)),
              (∀ t : Fin (k + 1), (cast heq q : ((Δ[1] : SSet.{u}) ⊗ A) _⦋k⦌).1 t = 0) →
              (tAug.map (leftCylinderEndpoint 0 A)).app (op X)
                ((tAug.map (snd (Δ[1] : SSet.{u}) A)).app (op X) q) = q := by
            intro X hX heq q hq; subst hX
            apply Prod.ext
            · apply stdSimplex.ext; intro t; exact (hq t).symm
            · rfl
          refine hcheck _ hX (cutLeft_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ A) m c₁ hc) p₁.1 fun t ↦ ?_
          have hcLt : c₁.val < m + 2 := c₁.isLt; have htLt := t.isLt
          let i : Fin (m + 1) := ⟨t.val, by omega⟩
          have hi := congrArg (fun α : (Δ[1] : SSet.{u}) _⦋m⦌ ↦ α i) h1
          rw [hLeftFst_lt c₁ hc p₁ i (by dsimp only [i]; omega),
            hRightFst_lt c₁ p₂ i (by dsimp only [i]; omega)] at hi
          exact hi
      · rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map]
        apply congrArg eR
        refine congrArg (Sigma.mk c₁) (Prod.ext ?_ ?_)
        · rw [htAug_id]; exact (Prod.mk.inj hp).1
        · have hp2 : p₁.2 = (tAug.map (snd (Δ[1] : SSet.{u}) B)).app _ p₂.2 := (Prod.mk.inj hp).2
          rw [hp2]
          cases hc : m + 1 - c₁.val with
          | zero =>
            have hunit : ∀ (X : AugmentedSimplexCategory) (hX : X = .star)
                (a b : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ B)).obj (op X)), a = b := by
              intro X hX a b; subst hX; change PUnit.{u + 1} at a b; exact Subsingleton.elim a b
            exact hunit _ (by change (jCutObj (WithInitial.of ⦋m⦌) (cutFin c₁)).left.2.unop = _; rw [cutRight_eq m c₁, hc]; rfl) _ p₂.2
          | succ k =>
            have hX : (jCutObj (WithInitial.of ⦋m⦌) (cutFin c₁)).left.2.unop = WithInitial.of ⦋k⦌ := by
              rw [cutRight_eq m c₁, hc]; rfl
            have hcheck : ∀ (X : AugmentedSimplexCategory) (hX : X = WithInitial.of ⦋k⦌)
                (heq : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ B)).obj (op X) = ((Δ[1] : SSet.{u}) ⊗ B) _⦋k⦌)
                (q : (tAug.{u}.obj ((Δ[1] : SSet.{u}) ⊗ B)).obj (op X)),
                (∀ t : Fin (k + 1), (cast heq q : ((Δ[1] : SSet.{u}) ⊗ B) _⦋k⦌).1 t = 1) →
                (tAug.map (leftCylinderEndpoint 1 B)).app (op X)
                  ((tAug.map (snd (Δ[1] : SSet.{u}) B)).app (op X) q) = q := by
              intro X hX heq q hq; subst hX
              apply Prod.ext
              · apply stdSimplex.ext; intro t; exact (hq t).symm
              · rfl
            refine hcheck _ hX (cutRight_obj_eq_succ ((Δ[1] : SSet.{u}) ⊗ B) m c₁ hc) p₂.2 fun t ↦ ?_
            have hcLt : c₁.val < m + 2 := c₁.isLt; have htLt := t.isLt
            let i : Fin (m + 1) := ⟨c₁.val + t.val, by omega⟩
            have hi := congrArg (fun α : (Δ[1] : SSet.{u}) _⦋m⦌ ↦ α i) h1
            rw [hLeftFst_ge c₁ p₁ i (by dsimp only [i]; omega),
              hRightFst_ge c₁ hc p₂ i (by dsimp only [i]; omega)] at hi
            have hsub : (⟨i.val - c₁.val, by omega⟩ : Fin (k + 1)) = t := Fin.ext (by dsimp only [i]; omega)
            simpa only [hsub] using hi.symm
  refine IsPushout.of_isColimit
    (c := PushoutCocone.mk (intervalJoinLeft A B) (intervalJoinRight A B) (intervalJoin_w A B)) ?_
  refine PushoutCocone.IsColimit.mk (intervalJoin_w A B)
    (fun s ↦
      { app := fun ⟨⟨m⟩⟩ ↦ (hDeg m).desc (s.inl.app (op ⦋m⦌)) (s.inr.app (op ⦋m⦌))
          (NatTrans.congr_app s.condition (op ⦋m⦌))
        naturality := fun ⟨⟨m₁⟩⟩ ⟨⟨m₂⟩⟩ φ ↦ by
          apply (hDeg m₁).hom_ext
          · rw [← Category.assoc, ← NatTrans.naturality (intervalJoinLeft A B) φ, Category.assoc,
              (hDeg m₂).inl_desc, ← Category.assoc, (hDeg m₁).inl_desc, s.inl.naturality]
          · rw [← Category.assoc, ← NatTrans.naturality (intervalJoinRight A B) φ, Category.assoc,
              (hDeg m₂).inr_desc, ← Category.assoc, (hDeg m₁).inr_desc, s.inr.naturality] })
    (fun s ↦ by
      apply SSet.hom_ext; rintro ⟨⟨m⟩⟩
      exact (hDeg m).inl_desc _ _ _)
    (fun s ↦ by
      apply SSet.hom_ext; rintro ⟨⟨m⟩⟩
      exact (hDeg m).inr_desc _ _ _)
    (fun s f hfl hfr ↦ by
      apply SSet.hom_ext; rintro ⟨⟨m⟩⟩
      apply (hDeg m).hom_ext
      · rw [(hDeg m).inl_desc]; exact NatTrans.congr_app hfl (op ⦋m⦌)
      · rw [(hDeg m).inr_desc]; exact NatTrans.congr_app hfr (op ⦋m⦌))

/-- The pushout base `P_K = (Δ¹ ⊗ K) ∪_K (Δ⁰ ⋆ K)` for the exact cone–cylinder identification
`Δ⁰ ⋆ P_K ≅ Δ¹ ⊗ (Δ⁰ ⋆ K)`. -/
abbrev coneCylBase (K : SSet.{u}) : SSet.{u} :=
  pushout (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K)

private def intervalPointJoinIso :
    ((Δ[1] : SSet.{u}) ⊗ Δ[0]) ≅ sJoin (Δ[0] : SSet.{u}) Δ[0] :=
  { hom := fst (Δ[1] : SSet.{u}) Δ[0]
    inv := CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (toPt Δ[1])
    hom_inv_id := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    inv_hom_id := by simp } ≪≫ (sJoinStdIso 0 0).symm

private theorem leftCylinderEndpoint_zero_intervalPointJoinIso :
    leftCylinderEndpoint 0 (Δ[0] : SSet.{u}) ≫ intervalPointJoinIso.hom =
      sJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono (sJoinStdIso 0 0).hom).1
  simp only [intervalPointJoinIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl

private theorem leftCylinderEndpoint_one_intervalPointJoinIso :
    leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) ≫ intervalPointJoinIso.hom =
      sJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono (sJoinStdIso 0 0).hom).1
  simp only [intervalPointJoinIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl

/-- Exact cone–cylinder isomorphism: `Δ⁰ ⋆ ((Δ¹ ⊗ K) ∪_K (Δ⁰ ⋆ K)) ≅ Δ¹ ⊗ (Δ⁰ ⋆ K)`. -/
def intervalProdConeIso (K : SSet.{u}) :
    sJoin (Δ[0] : SSet.{u}) (coneCylBase K) ≅
      (Δ[1] : SSet.{u}) ⊗ sJoin (Δ[0] : SSet.{u}) K := by
  let hP := IsPushout.of_hasPushout (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K)
  let F := LeanFormalizations.Quasicategories.simplicialJoinUnderLeft (Δ[0] : SSet.{u}) ⋙
    Under.forget (Δ[0] : SSet.{u})
  let : PreservesColimitsOfShape WalkingSpan F :=
    LeanFormalizations.Quasicategories.simplicialJoinLeft_preservesPushouts (Δ[0] : SSet.{u})
  have hFP : IsPushout
      (sJoinBif.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ leftCylinderEndpoint 1 K))
      (sJoinBif.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ sJoinInr (Δ[0] : SSet.{u}) K))
      (sJoinBif.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pushout.inl _ _))
      (sJoinBif.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pushout.inr _ _)) :=
    hP.map F
  let eTopRight : sJoin ((Δ[1] : SSet.{u}) ⊗ Δ[0]) K ≅
      sJoin (Δ[0] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) :=
    sJoinBif.mapIso (intervalPointJoinIso.prod (Iso.refl K)) ≪≫
      LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] K
  have hCompat : sJoinBif.map (leftCylinderEndpoint 0 (Δ[0] : SSet.{u}) ×ₘ 𝟙 K) ≫ eTopRight.hom =
      sJoinBif.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ sJoinInr (Δ[0] : SSet.{u}) K) := by
    simp only [eTopRight, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
      ← Category.assoc]
    rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
      leftCylinderEndpoint_zero_intervalPointJoinIso,
      LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator]
  have hJP := (intervalProdJoin_isPushout (Δ[0] : SSet.{u}) K).flip
  have hJP' : IsPushout
      (sJoinBif.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ leftCylinderEndpoint 1 K))
      (sJoinBif.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ sJoinInr (Δ[0] : SSet.{u}) K))
      (intervalJoinRight (Δ[0] : SSet.{u}) K)
      (eTopRight.inv ≫ intervalJoinLeft (Δ[0] : SSet.{u}) K) := by
    refine hJP.of_iso (Iso.refl _) (Iso.refl _) eTopRight (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simpa using hCompat
    · simp
    · simp
  exact hFP.isoIsPushout _ _ hJP'

theorem intervalProdConeIso_hom_inl (K : SSet.{u}) :
    sJoinBif.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pushout.inl (leftCylinderEndpoint 1 K)
        (sJoinInr (Δ[0] : SSet.{u}) K)) ≫
      (intervalProdConeIso K).hom =
      intervalJoinRight (Δ[0] : SSet.{u}) K := by
  dsimp only [intervalProdConeIso]
  exact IsPushout.inl_isoIsPushout_hom _ _ _ _

theorem intervalProdConeIso_hom_inr_comp (K : SSet.{u}) :
    sJoinInr (Δ[0] : SSet.{u}) (coneCylBase K) ≫ (intervalProdConeIso K).hom =
      pushout.desc
        ((Δ[1] : SSet.{u}) ◁ sJoinInr (Δ[0] : SSet.{u}) K)
        (leftCylinderEndpoint 1 (sJoin (Δ[0] : SSet.{u}) K))
        (by
          rw [leftCylinderEndpoint_one_simplicialJoin]
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, whiskerLeft_fst, intervalJoinLeft, lift_fst]
            rw [← Category.assoc (sJoinBif.map _), ← CategoryTheory.Functor.map_comp, prod_comp,
              Category.id_comp, ← Category.assoc (sJoinInr _ _),
              LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
              Category.assoc, ← Category.assoc (sJoinInr _ _),
              LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
            rw [leftCylinderEndpoint, lift_fst]
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
            apply stdSimplex.ext; intro i; rfl
          · simp only [Category.assoc, whiskerLeft_snd, intervalJoinLeft, lift_snd]
            rw [leftCylinderEndpoint, lift_snd_assoc, Category.id_comp,
              ← CategoryTheory.Functor.map_comp]
            have h1 : (leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) ×ₘ 𝟙 K) ≫
                (snd (Δ[1] : SSet.{u}) Δ[0] ×ₘ 𝟙 K) = 𝟙 _ := by
              apply Prod.ext <;> simp [leftCylinderEndpoint]
            rw [h1, CategoryTheory.Functor.map_id, Category.comp_id]) := by
  apply pushout.hom_ext
  · rw [← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, intervalProdConeIso_hom_inl, pushout.inl_desc]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [intervalJoinRight, Category.assoc, lift_fst, whiskerLeft_fst]
      rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        Category.assoc, ← Category.assoc (sJoinInr _ _),
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      have hσ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
          stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
      rw [hσ, Category.comp_id]
    · simp only [intervalJoinRight, Category.assoc, lift_snd, whiskerLeft_snd]
      rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
  · rw [← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, pushout.inr_desc]
    have hR : sJoinBif.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pushout.inr (leftCylinderEndpoint 1 K)
          (sJoinInr (Δ[0] : SSet.{u}) K)) ≫
        (intervalProdConeIso K).hom =
        (sJoinBif.mapIso (intervalPointJoinIso.prod (Iso.refl K)) ≪≫
          LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] K).inv ≫
        intervalJoinLeft (Δ[0] : SSet.{u}) K := by
      dsimp only [intervalProdConeIso]
      exact IsPushout.inr_isoIsPushout_hom _ _ _ _
    rw [hR, leftCylinderEndpoint_one_simplicialJoin]
    rw [← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
      leftCylinderEndpoint_one_intervalPointJoinIso,
      LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator]

theorem intervalProdConeIso_hom_leftEndpoint_zero (K : SSet.{u}) :
    sJoinBif.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (leftCylinderEndpoint 0 K ≫ pushout.inl (leftCylinderEndpoint 1 K)
          (sJoinInr (Δ[0] : SSet.{u}) K))) ≫
      (intervalProdConeIso K).hom =
      leftCylinderEndpoint 0 (sJoin (Δ[0] : SSet.{u}) K) := by
  have h1 : (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (leftCylinderEndpoint 0 K ≫ pushout.inl (leftCylinderEndpoint 1 K)
          (sJoinInr (Δ[0] : SSet.{u}) K))) =
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ leftCylinderEndpoint 0 K) ≫
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ pushout.inl _ _) := by
    apply Prod.ext <;> simp
  rw [h1, CategoryTheory.Functor.map_comp, Category.assoc, intervalProdConeIso_hom_inl,
    ← leftCylinderEndpoint_zero_simplicialJoin]

/-! ## Section 2: Pointwise limits in `Fun(Δ¹, C)` -/

private abbrev sOverEquiv {K C : SSet.{u}} (p : K ⟶ C) (A : SSet.{u}) :
    (A ⟶ simplicialOvercategory p) ≃ { f : sJoin A K ⟶ C // sJoinInr A K ≫ f = p } :=
  simplicialOvercategoryHomEquiv p A

private theorem sOverEquiv_restrict {A K L C : SSet.{u}} {p : L ⟶ C} {r : K ⟶ C}
    (i : K ⟶ L) (h : i ≫ p = r) (z : A ⟶ simplicialOvercategory p) :
    (sOverEquiv r A (z ≫ simplicialOvercategoryRestrict i h)).val =
      sJoinBif.map (𝟙 A ×ₘ i) ≫ (sOverEquiv p A z).val :=
  simplicialOvercategoryHomEquiv_restrict i h z

private theorem sOverEquiv_naturality {A B K C : SSet.{u}} (p : K ⟶ C)
    (g : A ⟶ B) (z : B ⟶ simplicialOvercategory p) :
    (sOverEquiv p A (g ≫ z)).val =
      sJoinBif.map (g ×ₘ 𝟙 K) ≫ (sOverEquiv p B z).val :=
  simplicialOvercategoryHomEquiv_naturality p g z

private theorem sOverEquiv_projection {A K C : SSet.{u}} (p : K ⟶ C)
    (z : A ⟶ simplicialOvercategory p) :
    sJoinInl A K ≫ (sOverEquiv p A z).val = z ≫ simplicialOvercategoryProjection p :=
  (simplicialOvercategoryProjection_homEquiv p z).symm

private abbrev sOverVertexEquiv {K C : SSet.{u}} (p : K ⟶ C) :
    (simplicialOvercategory p) _⦋0⦌ ≃
      { f : sJoin (Δ[0] : SSet.{u}) K ⟶ C // sJoinInr (Δ[0] : SSet.{u}) K ≫ f = p } :=
  simplicialOvercategoryVertexEquiv p

private theorem sOverVertexEquiv_apply_val {K C : SSet.{u}} (p : K ⟶ C)
    (x : (simplicialOvercategory p) _⦋0⦌) :
    (sOverVertexEquiv p x).val = (sOverEquiv p (Δ[0] : SSet.{u}) (SSet.yonedaEquiv.symm x)).val :=
  simplicialOvercategoryVertexEquiv_apply_val p x

private theorem isLimitDiagram_of_eq {K C : SSet.{u}} {f g : sJoin (Δ[0] : SSet.{u}) K ⟶ C}
    (h : f = g) (hf : IsLimitDiagram (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)) :
    IsLimitDiagram (g : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) := by
  subst h; exact hf

theorem leftCylinderEndpoint_naturality (i : Fin 2) {T U : SSet.{u}} (f : T ⟶ U) :
    leftCylinderEndpoint i T ≫ ((Δ[1] : SSet.{u}) ◁ f) = f ≫ leftCylinderEndpoint i U := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]

theorem leftAnodyneExtensions_leftCylinderEndpoint_zero (X : SSet.{u}) :
    leftAnodyneExtensions (leftCylinderEndpoint 0 X) := by
  rw [← LeanFormalizations.Quasicategories.ι₀_braiding_eq_leftCylinderEndpoint]
  exact leftFibrations.llp.comp_mem _ _
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialCylinderEndpoint X)
    (MorphismProperty.of_isIso _ _)

/-- A trivial Kan fibration preserves and reflects strong finality (`IsFinal`) of vertices. -/
theorem isFinal_iff_of_trivialKanFibrations {X Y : SSet.{u}} (π : X ⟶ Y)
    (hπ : trivialKanFibrations π) (x : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsFinal X x ↔
      LeanFormalizations.Quasicategories.IsFinal Y (π.app (op ⦋0⦌) x) := by
  constructor
  · intro hx n fY hfY
    let v : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
      SSet.const (LeanFormalizations.Quasicategories.boundaryLastVertex n)
    have hv_mono : Mono v := by
      have hsec : v ≫ toPt (∂Δ[n + 1] : SSet.{u}) = 𝟙 (Δ[0] : SSet.{u}) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      exact mono_of_mono_fac hsec
    have hsq : CommSq (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) v π fY := ⟨by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]
      exact hfY.symm⟩
    have hLift : HasLiftingProperty v π := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at hπ
      exact hπ v hv_mono
    obtain ⟨⟨l⟩⟩ := hLift.sq_hasLift hsq
    have hlv : l.l.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n) = x := by
      have h := congrArg (fun m ↦ SSet.yonedaEquiv m) l.fac_left
      simpa only [v, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h
    obtain ⟨g, hg⟩ := hx n l.l hlv
    exact ⟨g ≫ π, by rw [← Category.assoc, hg, l.fac_right]⟩
  · intro hy n f hf
    have hfY : (f ≫ π).app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n) =
        π.app (op ⦋0⦌) x := by
      change π.app (op ⦋0⦌) (f.app (op ⦋0⦌) _) = _
      rw [hf]
    obtain ⟨gY, hgY⟩ := hy n (f ≫ π) hfY
    have hsq : CommSq f (SSet.boundary (n + 1)).ι π gY := ⟨hgY.symm⟩
    have hLift : HasLiftingProperty (SSet.boundary (n + 1)).ι π := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at hπ
      exact hπ (SSet.boundary (n + 1)).ι inferInstance
    obtain ⟨⟨l⟩⟩ := hLift.sq_hasLift hsq
    exact ⟨l.l, l.fac_left⟩

/-- A map `f : Δ⁰ ⋆ K ⟶ C` is a limit diagram iff the overcategory restriction
`C_{/f} ⟶ C_{/f|_K}` is a trivial Kan fibration. -/
theorem isLimitDiagram_iff_trivialKanFibrations_restrict {K C : SSet.{u}}
    (f : sJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) ↔
      trivialKanFibrations
        (simplicialOvercategoryRestrict (p := f) (r := sJoinInr (Δ[0] : SSet.{u}) K ≫ f)
          (sJoinInr (Δ[0] : SSet.{u}) K) rfl) := by
  let f' : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C := f
  let p : K ⟶ C := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f'
  let c : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨f', rfl⟩
  let c' := (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c
  have hc : LeanFormalizations.Quasicategories.overcategoryConeDiagram p c' = f := by
    let v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p := SSet.yonedaEquiv.symm c
    let m := v ≫ (simplicialOvercategoryIsoShared p).hom
    let e := (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv
      (Δ[0] : SSet.{u}) (Under.mk p)
    let t := e.symm m
    have ht : t.right = (sOverEquiv p (Δ[0] : SSet.{u}) v).val :=
      simplicialOvercategoryIsoShared_homEquiv p v
    have hv : (sOverEquiv p (Δ[0] : SSet.{u}) v).val = f := by
      dsimp only [v]
      rw [← sOverVertexEquiv_apply_val]
      exact congrArg Subtype.val ((sOverVertexEquiv p).apply_symm_apply _)
    have hmt : e t = m := e.apply_symm_apply m
    have hv₀ : (e t).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = c' :=
      (congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.leftJoinExtensions p ↦
        z.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) hmt).trans
        (congrArg ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌))
          (SSet.yonedaEquiv_symm_app_id c))
    have h1 : LeanFormalizations.Quasicategories.overcategoryConeDiagram p c' = c'.right :=
      LeanFormalizations.Quasicategories.overcategoryConeDiagram_eq_right p c'
    have h2 : c'.right = ((e t).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).right :=
      congrArg Under.Hom.right hv₀.symm
    have h3 : ((e t).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).right =
        sJoinBif.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) ×ₘ 𝟙 K) ≫ t.right :=
      LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right t (op ⦋0⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    have h4 : sJoinBif.map
        (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) ×ₘ 𝟙 K) ≫ t.right =
        t.right := by
      rw [Equiv.symm_apply_apply, ← prod_id, CategoryTheory.Functor.map_id]
      exact Category.id_comp t.right
    exact h1.trans (h2.trans (h3.trans (h4.trans (ht.trans hv))))
  change IsLimitDiagram f' ↔ _
  unfold IsLimitDiagram
  rw [isInfinityLimit_iff_isLimitCone p c]
  unfold LeanFormalizations.Quasicategories.IsLimitCone
  rw [LeanFormalizations.Quasicategories.isFinal_iff_rlp_leftJoinExtensionsProjection c',
    ← LeanFormalizations.Quasicategories.iteratedOvercategoryIso_hom_comp_restrict p c',
    ← Category.assoc,
    (MorphismProperty.monomorphisms SSet.{u}).rlp.cancel_right_of_respectsIso,
    (MorphismProperty.monomorphisms SSet.{u}).rlp.cancel_left_of_respectsIso,
    trivialKanFibrations_eq_rlp_monomorphisms]
  have hCmp := simplicialOvercategoryRestrict_isoShared (sJoinInr (Δ[0] : SSet.{u}) K) f
  have hIso := (MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (simplicialOvercategoryIsoShared f) (simplicialOvercategoryIsoShared (sJoinInr (Δ[0] : SSet.{u}) K ≫ f)) hCmp.symm)
  exact ⟨fun h ↦ hIso.2 (by rwa [← hc]), fun h ↦ by rw [hc]; exact hIso.1 h⟩

private theorem trivialKanFibrations_simplicialOvercategoryRestrict_of_eq {A B C : SSet.{u}}
    (i : A ⟶ B) {p : B ⟶ C} {r : A ⟶ C} (h : i ≫ p = r)
    (hr : trivialKanFibrations (simplicialOvercategoryRestrict (p := p) (r := i ≫ p) i rfl)) :
    trivialKanFibrations (simplicialOvercategoryRestrict i h) := by
  subst h; exact hr

/-- Overcategory restriction along any left anodyne morphism into a quasicategory is a
trivial Kan fibration. -/
theorem trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    {A B C : SSet.{u}} [C.Quasicategory] (i : A ⟶ B) (hi : leftAnodyneExtensions i)
    {p : B ⟶ C} {r : A ⟶ C} (h : i ≫ p = r) :
    trivialKanFibrations (simplicialOvercategoryRestrict i h) := by
  subst h
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  have hShared := LeanFormalizations.Quasicategories.rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne
    i hi p
  have hCmp := simplicialOvercategoryRestrict_isoShared i p
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (simplicialOvercategoryIsoShared p) (simplicialOvercategoryIsoShared (i ≫ p))
      hCmp.symm)).2 hShared

/-- If `d : coneCylBase K ⟶ C` restricts on `Δ⁰ ⋆ K` to a limit diagram `c1`, then the
restriction map `C_{/d} ⟶ C_{/d₀}` (where `d₀` is the `{0} ⊗ K` face) is a trivial Kan fibration. -/
theorem trivialKanFibrations_coneCylBase_restrict_zero {K C : SSet.{u}} [C.Quasicategory]
    (d : coneCylBase K ⟶ C)
    (hc1 : IsLimitDiagram (pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ d)) :
    trivialKanFibrations
      (simplicialOvercategoryRestrict
        (p := d)
        (r := (leftCylinderEndpoint 0 K ≫ pushout.inl (leftCylinderEndpoint 1 K)
          (sJoinInr (Δ[0] : SSet.{u}) K)) ≫ d)
        (leftCylinderEndpoint 0 K ≫ pushout.inl (leftCylinderEndpoint 1 K)
          (sJoinInr (Δ[0] : SSet.{u}) K)) rfl) := by
  let inlP := pushout.inl (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K)
  let inrP := pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K)
  let pCyl : (Δ[1] : SSet.{u}) ⊗ K ⟶ C := inlP ≫ d
  let c1 : sJoin (Δ[0] : SSet.{u}) K ⟶ C := inrP ≫ d
  let p1 : K ⟶ C := sJoinInr (Δ[0] : SSet.{u}) K ≫ c1
  have hpo := IsPushout.of_hasPushout (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K)
  have hpb := isPullback_simplicialOvercategoryRestrict_of_isPushout hpo
    (p := d) (pB := pCyl) (pD := c1) (pA := p1) rfl rfl
    (by dsimp only [pCyl, c1, p1, inlP, inrP]; rw [← Category.assoc, pushout.condition, Category.assoc])
    rfl
  have h1 : trivialKanFibrations (simplicialOvercategoryRestrict (p := c1) (r := p1)
      (sJoinInr (Δ[0] : SSet.{u}) K) rfl) :=
    (isLimitDiagram_iff_trivialKanFibrations_restrict c1).1 hc1
  have hStep1 : trivialKanFibrations (simplicialOvercategoryRestrict (p := d) (r := pCyl) inlP rfl) :=
    trivialKanFibrations.of_isPullback hpb.flip h1
  have hStep2 : trivialKanFibrations (simplicialOvercategoryRestrict (p := pCyl)
      (r := leftCylinderEndpoint 0 K ≫ pCyl) (leftCylinderEndpoint 0 K) rfl) :=
    trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne (leftCylinderEndpoint 0 K)
      (leftAnodyneExtensions_leftCylinderEndpoint_zero K) rfl
  have hComp : simplicialOvercategoryRestrict (p := d) (r := pCyl) inlP rfl ≫
      simplicialOvercategoryRestrict (p := pCyl) (r := leftCylinderEndpoint 0 K ≫ pCyl)
        (leftCylinderEndpoint 0 K) rfl =
      simplicialOvercategoryRestrict (p := d)
        (r := (leftCylinderEndpoint 0 K ≫ inlP) ≫ d) (leftCylinderEndpoint 0 K ≫ inlP) rfl := by
    apply (sOverEquiv _ _).injective
    apply Subtype.ext
    rw [sOverEquiv_restrict, ← Category.id_comp (simplicialOvercategoryRestrict (p := d) inlP rfl),
      ← Category.id_comp (simplicialOvercategoryRestrict (p := d) (leftCylinderEndpoint 0 K ≫ inlP) rfl),
      sOverEquiv_restrict, sOverEquiv_restrict, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      prod_comp, Category.id_comp]
  rw [← hComp]
  exact trivialKanFibrations.comp_mem _ _ hStep1 hStep2

/-- Under `intervalProdConeIso`, a cone `q : Δ⁰ ⋆ K ⟶ Fun(Δ¹, C)` whose target cone `q ≫ ev₁`
is a limit diagram determines a limit cone `H : Δ⁰ ⋆ coneCylBase K ⟶ C` iff its source cone
`q ≫ ev₀` is a limit diagram. -/
theorem isLimitDiagram_intervalCone_iff {K C : SSet.{u}} [C.Quasicategory]
    (q : sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hq1 : IsLimitDiagram (q ≫ arrowEndpoint C 1 : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)) :
    IsLimitDiagram ((intervalProdConeIso K).hom ≫ MonoidalClosed.uncurry q :
        simplicialJoin (Δ[0] : SSet.{u}) (coneCylBase K) ⟶ C) ↔
      IsLimitDiagram (q ≫ arrowEndpoint C 0 : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) := by
  let H : sJoin (Δ[0] : SSet.{u}) (coneCylBase K) ⟶ C :=
    (intervalProdConeIso K).hom ≫ MonoidalClosed.uncurry q
  let d : coneCylBase K ⟶ C := sJoinInr (Δ[0] : SSet.{u}) (coneCylBase K) ≫ H
  let inlP := pushout.inl (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K)
  let q0 : sJoin (Δ[0] : SSet.{u}) K ⟶ C := q ≫ arrowEndpoint C 0
  let q1 : sJoin (Δ[0] : SSet.{u}) K ⟶ C := q ≫ arrowEndpoint C 1
  have hInr : pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ d = q1 := by
    dsimp only [d, H, q1]
    rw [← Category.assoc, Category.assoc (pushout.inr _ _), ← Category.assoc (sJoinInr _ _),
      intervalProdConeIso_hom_inr_comp, pushout.inr_desc_assoc, ← curry_arrowEndpoint,
      MonoidalClosed.curry_uncurry]
  have hLeft0 : sJoinBif.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (leftCylinderEndpoint 0 K ≫ inlP)) ≫ H = q0 := by
    dsimp only [H, q0, inlP]
    rw [← Category.assoc, intervalProdConeIso_hom_leftEndpoint_zero,
      ← curry_arrowEndpoint, MonoidalClosed.curry_uncurry]
  have hBase0 : (leftCylinderEndpoint 0 K ≫ inlP) ≫ d = sJoinInr (Δ[0] : SSet.{u}) K ≫ q0 := by
    rw [← hLeft0, ← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
    rfl
  have hπ := trivialKanFibrations_coneCylBase_restrict_zero d (isLimitDiagram_of_eq hInr.symm hq1)
  let π : simplicialOvercategory d ⟶ simplicialOvercategory (sJoinInr (Δ[0] : SSet.{u}) K ≫ q0) :=
    simplicialOvercategoryRestrict (p := d) (r := sJoinInr (Δ[0] : SSet.{u}) K ≫ q0)
      (leftCylinderEndpoint 0 K ≫ inlP) hBase0
  have hπ_triv : trivialKanFibrations π :=
    trivialKanFibrations_simplicialOvercategoryRestrict_of_eq _ hBase0 hπ
  let cH : (simplicialOvercategory d) _⦋0⦌ := (sOverVertexEquiv d).symm ⟨H, rfl⟩
  let c0 : (simplicialOvercategory (sJoinInr (Δ[0] : SSet.{u}) K ≫ q0)) _⦋0⦌ :=
    (sOverVertexEquiv _).symm ⟨q0, rfl⟩
  have hMap : π.app (op ⦋0⦌) cH = c0 := by
    apply (sOverVertexEquiv _).injective
    apply Subtype.ext
    rw [sOverVertexEquiv_apply_val]
    have hy : SSet.yonedaEquiv.symm (π.app (op ⦋0⦌) cH) = SSet.yonedaEquiv.symm cH ≫ π := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hy, sOverEquiv_restrict, ← sOverVertexEquiv_apply_val,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hLeft0
  have h1 : IsLimitDiagram (H : simplicialJoin (Δ[0] : SSet.{u}) (coneCylBase K) ⟶ C) ↔
      LeanFormalizations.Quasicategories.IsFinal (simplicialOvercategory d) cH := by
    unfold IsLimitDiagram
    rw [isInfinityLimit_iff_trivialKanFibrations,
      ← isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection]
    rfl
  have h2 : IsLimitDiagram (q0 : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) ↔
      LeanFormalizations.Quasicategories.IsFinal (simplicialOvercategory (sJoinInr (Δ[0] : SSet.{u}) K ≫ q0)) c0 := by
    unfold IsLimitDiagram
    rw [isInfinityLimit_iff_trivialKanFibrations,
      ← isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection]
    rfl
  change IsLimitDiagram (H : simplicialJoin (Δ[0] : SSet.{u}) (coneCylBase K) ⟶ C) ↔
    IsLimitDiagram (q0 : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
  rw [h1, h2, ← hMap]
  exact isFinal_iff_of_trivialKanFibrations π hπ_triv cH

/-- **Pointwise limits in `Fun(Δ¹, C)` (sufficiency).** If a cone `q : Δ⁰ ⋆ K ⟶ Fun(Δ¹, C)` in the
arrow ∞-category of a quasicategory `C` evaluates to limit diagrams at both endpoints `0` and `1`,
then `q` is a limit diagram in `Fun(Δ¹, C)`. -/
theorem isLimitDiagram_arrow_of_eval {K C : SSet.{u}} [C.Quasicategory]
    (q : sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hq0 : IsLimitDiagram (q ≫ arrowEndpoint C 0))
    (hq1 : IsLimitDiagram (q ≫ arrowEndpoint C 1)) :
    IsLimitDiagram q := by
  rw [isLimitDiagram_iff_trivialKanFibrations_restrict, trivialKanFibrations_iff]
  intro m
  constructor
  intro u v sq
  let p := sJoinInr (Δ[0] : SSet.{u}) K ≫ q
  let q1 := q ≫ arrowEndpoint C 1
  let p1 := sJoinInr (Δ[0] : SSet.{u}) K ≫ q1
  let H : sJoin (Δ[0] : SSet.{u}) (coneCylBase K) ⟶ C :=
    (intervalProdConeIso K).hom ≫ MonoidalClosed.uncurry q
  let d : coneCylBase K ⟶ C := sJoinInr (Δ[0] : SSet.{u}) (coneCylBase K) ≫ H
  have hH_lim : IsLimitDiagram H := (isLimitDiagram_intervalCone_iff q hq1).2 hq0
  have hq1_triv : trivialKanFibrations
      (simplicialOvercategoryRestrict (p := q1) (r := p1) (sJoinInr (Δ[0] : SSet.{u}) K) rfl) :=
    (isLimitDiagram_iff_trivialKanFibrations_restrict q1).1 hq1
  have hH_triv : trivialKanFibrations
      (simplicialOvercategoryRestrict (p := H) (r := d) (sJoinInr (Δ[0] : SSet.{u}) (coneCylBase K)) rfl) :=
    (isLimitDiagram_iff_trivialKanFibrations_restrict H).1 hH_lim
  -- Unpack `u` and `v` as join extensions into `Fun(Δ¹, C)`, then uncurry into `C`:
  let U := sOverEquiv q (∂Δ[m] : SSet.{u}) u
  let V := sOverEquiv p (Δ[m] : SSet.{u}) v
  let U' : (Δ[1] : SSet.{u}) ⊗ sJoin (∂Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) ⟶ C :=
    MonoidalClosed.uncurry U.val
  let V' : (Δ[1] : SSet.{u}) ⊗ sJoin (Δ[m] : SSet.{u}) K ⟶ C :=
    MonoidalClosed.uncurry V.val
  have hUV : sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ sJoinInr (Δ[0] : SSet.{u}) K) ≫ U.val =
      sJoinBif.map ((SSet.boundary m).ι ×ₘ 𝟙 K) ≫ V.val := by
    have h1 := congrArg (fun f ↦ (sOverEquiv p (∂Δ[m] : SSet.{u}) f).val) sq.w
    rw [sOverEquiv_restrict, sOverEquiv_naturality] at h1
    exact h1
  have hUV' : ((Δ[1] : SSet.{u}) ◁ sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ sJoinInr (Δ[0] : SSet.{u}) K)) ≫ U' =
      ((Δ[1] : SSet.{u}) ◁ sJoinBif.map ((SSet.boundary m).ι ×ₘ 𝟙 K)) ≫ V' := by
    dsimp only [U', V']
    rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left, hUV]
  -- Stage 1: Fill `(Δ¹ ⊗ Δ[m]) ⋆ (Δ⁰ ⋆ K) ⟶ C` using `IsLimitDiagram q1`:
  let uL_val : sJoin ((Δ[1] : SSet.{u}) ⊗ (∂Δ[m] : SSet.{u})) (sJoin (Δ[0] : SSet.{u}) K) ⟶ C :=
    intervalJoinLeft (∂Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) ≫ U'
  let vL_val : sJoin ((Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})) K ⟶ C :=
    intervalJoinLeft (Δ[m] : SSet.{u}) K ≫ V'
  have huL_inr : sJoinInr ((Δ[1] : SSet.{u}) ⊗ (∂Δ[m] : SSet.{u})) (sJoin (Δ[0] : SSet.{u}) K) ≫ uL_val = q1 := by
    dsimp only [uL_val, U', q1]
    have hinr : sJoinInr ((Δ[1] : SSet.{u}) ⊗ (∂Δ[m] : SSet.{u})) (sJoin (Δ[0] : SSet.{u}) K) ≫
        intervalJoinLeft (∂Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) =
        leftCylinderEndpoint 1 (sJoin (Δ[0] : SSet.{u}) K) ≫
          ((Δ[1] : SSet.{u}) ◁ sJoinInr (∂Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [intervalJoinLeft, leftCylinderEndpoint, Category.assoc, lift_fst, whiskerLeft_fst]
        rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
          Category.assoc, ← Category.assoc (sJoinInr _ _),
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro i; rfl
      · simp only [intervalJoinLeft, leftCylinderEndpoint, Category.assoc, lift_snd, lift_snd_assoc,
          whiskerLeft_snd, Category.id_comp]
        rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
    rw [← Category.assoc, hinr, Category.assoc, ← MonoidalClosed.uncurry_natural_left, U.property,
      ← curry_arrowEndpoint, MonoidalClosed.curry_uncurry]
  have hvL_inr : sJoinInr ((Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})) K ≫ vL_val = p1 := by
    dsimp only [vL_val, V', p1, q1, p]
    have hinr : sJoinInr ((Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})) K ≫
        intervalJoinLeft (Δ[m] : SSet.{u}) K =
        leftCylinderEndpoint 1 K ≫ ((Δ[1] : SSet.{u}) ◁ sJoinInr (Δ[m] : SSet.{u}) K) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [intervalJoinLeft, leftCylinderEndpoint, Category.assoc, lift_fst, whiskerLeft_fst]
        rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
          Category.assoc, ← Category.assoc (sJoinInr _ _),
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro i; rfl
      · simp only [intervalJoinLeft, leftCylinderEndpoint, Category.assoc, lift_snd, lift_snd_assoc,
          whiskerLeft_snd, Category.id_comp]
        rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
    rw [← Category.assoc, hinr, Category.assoc, ← MonoidalClosed.uncurry_natural_left, V.property,
      ← curry_arrowEndpoint, MonoidalClosed.curry_uncurry, Category.assoc]
  let uL : (Δ[1] : SSet.{u}) ⊗ (∂Δ[m] : SSet.{u}) ⟶ simplicialOvercategory q1 :=
    (sOverEquiv q1 _).symm ⟨uL_val, huL_inr⟩
  let vL : (Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ simplicialOvercategory p1 :=
    (sOverEquiv p1 _).symm ⟨vL_val, hvL_inr⟩
  have hsqL : CommSq uL ((Δ[1] : SSet.{u}) ◁ (SSet.boundary m).ι)
      (simplicialOvercategoryRestrict (p := q1) (r := p1) (sJoinInr (Δ[0] : SSet.{u}) K) rfl) vL := ⟨by
    apply (sOverEquiv p1 _).injective
    apply Subtype.ext
    rw [sOverEquiv_restrict, sOverEquiv_naturality,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    dsimp only [uL_val, vL_val]
    have hid1 : 𝟙 ((Δ[1] : SSet.{u}) ⊗ (∂Δ[m] : SSet.{u})) = (Δ[1] : SSet.{u}) ◁ 𝟙 (∂Δ[m] : SSet.{u}) := by
      simp
    rw [hid1, ← Category.assoc, ← Category.assoc,
      intervalJoinLeft_naturality (𝟙 (∂Δ[m] : SSet.{u})) (sJoinInr (Δ[0] : SSet.{u}) K),
      intervalJoinLeft_naturality (SSet.boundary m).ι (𝟙 K),
      Category.assoc, Category.assoc, hUV']⟩
  have hMonoL : Mono ((Δ[1] : SSet.{u}) ◁ (SSet.boundary m).ι) := by
    have : ∀ d', Mono (((Δ[1] : SSet.{u}) ◁ (SSet.boundary m).ι).app d') := fun d' ↦ by
      rw [mono_iff_injective]
      intro a b hab
      change (a.1, a.2.1) = (b.1, b.2.1) at hab
      exact Prod.ext (Prod.mk.inj hab).1 (Subtype.ext (Prod.mk.inj hab).2)
    exact NatTrans.mono_of_mono_app _
  have hLiftL : HasLiftingProperty ((Δ[1] : SSet.{u}) ◁ (SSet.boundary m).ι)
      (simplicialOvercategoryRestrict (p := q1) (r := p1) (sJoinInr (Δ[0] : SSet.{u}) K) rfl) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hq1_triv
    exact hq1_triv _ hMonoL
  obtain ⟨⟨lL⟩⟩ := hLiftL.sq_hasLift hsqL
  let wL := sOverEquiv q1 ((Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})) lL.l
  have hwL_left : sJoinBif.map (((Δ[1] : SSet.{u}) ◁ (SSet.boundary m).ι) ×ₘ 𝟙 (sJoin (Δ[0] : SSet.{u}) K)) ≫
      wL.val = uL_val := by
    have h := congrArg (fun f ↦ (sOverEquiv q1 _ f).val) lL.fac_left
    rwa [sOverEquiv_naturality, Equiv.apply_symm_apply] at h
  have hwL_right : sJoinBif.map (𝟙 ((Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})) ×ₘ sJoinInr (Δ[0] : SSet.{u}) K) ≫
      wL.val = vL_val := by
    have h := congrArg (fun f ↦ (sOverEquiv p1 _ f).val) lL.fac_right
    rwa [sOverEquiv_restrict, Equiv.apply_symm_apply] at h
  -- Stage 2: Fill `Δ[m] ⋆ (Δ⁰ ⋆ coneCylBase K) ⟶ C` using `IsLimitDiagram H`:
  let uR_val : sJoin (∂Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) (coneCylBase K)) ⟶ C :=
    sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ (intervalProdConeIso K).hom) ≫
      intervalJoinRight (∂Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) ≫ U'
  have huR_inr : sJoinInr (∂Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) (coneCylBase K)) ≫ uR_val = H := by
    dsimp only [uR_val, U', H]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc (sJoinInr _ _)]
    have hinr : sJoinInr (∂Δ[m] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ sJoin (Δ[0] : SSet.{u}) K) ≫
        intervalJoinRight (∂Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) =
        ((Δ[1] : SSet.{u}) ◁ sJoinInr (∂Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [intervalJoinRight, Category.assoc, lift_fst, whiskerLeft_fst]
        rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
          Category.assoc, ← Category.assoc (sJoinInr _ _),
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        have hσ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
            stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
        rw [hσ, Category.comp_id]
      · simp only [intervalJoinRight, Category.assoc, lift_snd, whiskerLeft_snd]
        rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
    rw [hinr, ← MonoidalClosed.uncurry_natural_left, U.property]
  -- Build `vR_val : Δ[m] ⋆ coneCylBase K ⟶ C` by gluing `V'` (on `Δ¹ ⊗ K`) and `wL` (on `Δ⁰ ⋆ K`):
  let F_m := LeanFormalizations.Quasicategories.simplicialJoinUnderLeft (Δ[m] : SSet.{u}) ⋙
    Under.forget (Δ[m] : SSet.{u})
  let : PreservesColimitsOfShape WalkingSpan F_m :=
    LeanFormalizations.Quasicategories.simplicialJoinLeft_preservesPushouts (Δ[m] : SSet.{u})
  have hPush_m : IsPushout
      (sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ leftCylinderEndpoint 1 K))
      (sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ sJoinInr (Δ[0] : SSet.{u}) K))
      (sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ pushout.inl (leftCylinderEndpoint 1 K)
        (sJoinInr (Δ[0] : SSet.{u}) K)))
      (sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ pushout.inr (leftCylinderEndpoint 1 K)
        (sJoinInr (Δ[0] : SSet.{u}) K))) :=
    (IsPushout.of_hasPushout (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K)).map F_m
  let vR_inl : sJoin (Δ[m] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ K) ⟶ C :=
    intervalJoinRight (Δ[m] : SSet.{u}) K ≫ V'
  let vR_inr : sJoin (Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) ⟶ C :=
    sJoinBif.map (leftCylinderEndpoint 0 (Δ[m] : SSet.{u}) ×ₘ 𝟙 (sJoin (Δ[0] : SSet.{u}) K)) ≫ wL.val
  have hvR_compat : sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ leftCylinderEndpoint 1 K) ≫ vR_inl =
      sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ sJoinInr (Δ[0] : SSet.{u}) K) ≫ vR_inr := by
    dsimp only [vR_inl, vR_inr]
    rw [← Category.assoc, ← intervalJoin_w (Δ[m] : SSet.{u}) K, Category.assoc]
    have hcomm : sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ sJoinInr (Δ[0] : SSet.{u}) K) ≫
        sJoinBif.map (leftCylinderEndpoint 0 (Δ[m] : SSet.{u}) ×ₘ 𝟙 (sJoin (Δ[0] : SSet.{u}) K)) =
        sJoinBif.map (leftCylinderEndpoint 0 (Δ[m] : SSet.{u}) ×ₘ 𝟙 K) ≫
        sJoinBif.map (𝟙 ((Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})) ×ₘ sJoinInr (Δ[0] : SSet.{u}) K) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      apply congrArg sJoinBif.map
      apply Prod.ext <;> simp
    rw [← Category.assoc (sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ sJoinInr (Δ[0] : SSet.{u}) K)),
      hcomm, Category.assoc, hwL_right]
  let vR_val : sJoin (Δ[m] : SSet.{u}) (coneCylBase K) ⟶ C :=
    hPush_m.desc vR_inl vR_inr hvR_compat
  have hvR_inr : sJoinInr (Δ[m] : SSet.{u}) (coneCylBase K) ≫ vR_val = d := by
    apply pushout.hom_ext
    · rw [← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        Category.assoc, hPush_m.inl_desc]
      dsimp only [d, H, vR_inl, V']
      rw [← Category.assoc (sJoinInr (Δ[0] : SSet.{u}) (coneCylBase K)),
        intervalProdConeIso_hom_inr_comp, ← Category.assoc (pushout.inl _ _),
        pushout.inl_desc]
      have hinr : sJoinInr (Δ[m] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ K) ≫ intervalJoinRight (Δ[m] : SSet.{u}) K =
          ((Δ[1] : SSet.{u}) ◁ sJoinInr (Δ[m] : SSet.{u}) K) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [intervalJoinRight, Category.assoc, lift_fst, whiskerLeft_fst]
          rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
            Category.assoc, ← Category.assoc (sJoinInr _ _),
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
          have hσ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
              stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
          rw [hσ, Category.comp_id]
        · simp only [intervalJoinRight, Category.assoc, lift_snd, whiskerLeft_snd]
          rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
      rw [← Category.assoc, hinr, ← MonoidalClosed.uncurry_natural_left, V.property,
        ← MonoidalClosed.uncurry_natural_left]
    · rw [← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        Category.assoc, hPush_m.inr_desc]
      dsimp only [d, H, vR_inr]
      rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        Category.id_comp, wL.property, ← Category.assoc, Category.assoc (pushout.inr _ _),
        ← Category.assoc (sJoinInr _ _), intervalProdConeIso_hom_inr_comp, pushout.inr_desc_assoc,
        ← curry_arrowEndpoint, MonoidalClosed.curry_uncurry]
  let uR : (∂Δ[m] : SSet.{u}) ⟶ simplicialOvercategory H :=
    (sOverEquiv H _).symm ⟨uR_val, huR_inr⟩
  let vR : (Δ[m] : SSet.{u}) ⟶ simplicialOvercategory d :=
    (sOverEquiv d _).symm ⟨vR_val, hvR_inr⟩
  have hsqR : CommSq uR (SSet.boundary m).ι
      (simplicialOvercategoryRestrict (p := H) (r := d) (sJoinInr (Δ[0] : SSet.{u}) (coneCylBase K)) rfl) vR := ⟨by
    apply (sOverEquiv d _).injective
    apply Subtype.ext
    rw [sOverEquiv_restrict, sOverEquiv_naturality,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    dsimp only
    let F_b := LeanFormalizations.Quasicategories.simplicialJoinUnderLeft (∂Δ[m] : SSet.{u}) ⋙
      Under.forget (∂Δ[m] : SSet.{u})
    let : PreservesColimitsOfShape WalkingSpan F_b :=
      LeanFormalizations.Quasicategories.simplicialJoinLeft_preservesPushouts (∂Δ[m] : SSet.{u})
    have hPush_b : IsPushout
        (sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ leftCylinderEndpoint 1 K))
        (sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ sJoinInr (Δ[0] : SSet.{u}) K))
        (sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ pushout.inl (leftCylinderEndpoint 1 K)
          (sJoinInr (Δ[0] : SSet.{u}) K)))
        (sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ pushout.inr (leftCylinderEndpoint 1 K)
          (sJoinInr (Δ[0] : SSet.{u}) K))) :=
      (IsPushout.of_hasPushout (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K)).map F_b
    apply hPush_b.hom_ext
    · -- On `∂Δ[m] ⋆ (Δ¹ ⊗ K)`:
      have hcomm1 : sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ pushout.inl _ _) ≫
          sJoinBif.map ((SSet.boundary m).ι ×ₘ 𝟙 (coneCylBase K)) =
          sJoinBif.map ((SSet.boundary m).ι ×ₘ 𝟙 ((Δ[1] : SSet.{u}) ⊗ K)) ≫
          sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ pushout.inl _ _) := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        apply congrArg sJoinBif.map; apply Prod.ext <;> simp
      rw [← Category.assoc (sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ pushout.inl _ _)) (sJoinBif.map ((SSet.boundary m).ι ×ₘ _)),
        hcomm1, Category.assoc, hPush_m.inl_desc]
      dsimp only [uR_val, vR_inl]
      have hStep1 : sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ pushout.inl (leftCylinderEndpoint 1 K)
            (sJoinInr (Δ[0] : SSet.{u}) K)) ≫
          sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ sJoinInr (Δ[0] : SSet.{u}) (coneCylBase K)) ≫
          sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ (intervalProdConeIso K).hom) =
          sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ ((Δ[1] : SSet.{u}) ◁ sJoinInr (Δ[0] : SSet.{u}) K)) := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        apply congrArg sJoinBif.map
        apply Prod.ext
        · simp
        · change pushout.inl _ _ ≫ sJoinInr (Δ[0] : SSet.{u}) (coneCylBase K) ≫ (intervalProdConeIso K).hom = _
          rw [intervalProdConeIso_hom_inr_comp, pushout.inl_desc]
      have hStep1' := congrArg (· ≫ intervalJoinRight (∂Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) ≫ U') hStep1
      simp only [Category.assoc] at hStep1'
      rw [hStep1', ← Category.assoc (sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ _)),
        intervalJoinRight_naturality (𝟙 (∂Δ[m] : SSet.{u})) (sJoinInr (Δ[0] : SSet.{u}) K),
        ← Category.assoc (sJoinBif.map ((SSet.boundary m).ι ×ₘ 𝟙 _)),
        ← whiskerLeft_id (Δ[1] : SSet.{u}) K,
        intervalJoinRight_naturality (SSet.boundary m).ι (𝟙 K),
        Category.assoc, Category.assoc, hUV']
    · -- On `∂Δ[m] ⋆ (Δ⁰ ⋆ K)`:
      have hcomm2 : sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ pushout.inr _ _) ≫
          sJoinBif.map ((SSet.boundary m).ι ×ₘ 𝟙 (coneCylBase K)) =
          sJoinBif.map ((SSet.boundary m).ι ×ₘ 𝟙 (sJoin (Δ[0] : SSet.{u}) K)) ≫
          sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ pushout.inr _ _) := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        apply congrArg sJoinBif.map; apply Prod.ext <;> simp
      rw [← Category.assoc (sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ pushout.inr _ _)) (sJoinBif.map ((SSet.boundary m).ι ×ₘ _)),
        hcomm2, Category.assoc, hPush_m.inr_desc]
      dsimp only [uR_val, vR_inr]
      have hcomm3 : sJoinBif.map ((SSet.boundary m).ι ×ₘ 𝟙 (sJoin (Δ[0] : SSet.{u}) K)) ≫
          sJoinBif.map (leftCylinderEndpoint 0 (Δ[m] : SSet.{u}) ×ₘ 𝟙 (sJoin (Δ[0] : SSet.{u}) K)) =
          sJoinBif.map (leftCylinderEndpoint 0 (∂Δ[m] : SSet.{u}) ×ₘ 𝟙 (sJoin (Δ[0] : SSet.{u}) K)) ≫
          sJoinBif.map (((Δ[1] : SSet.{u}) ◁ (SSet.boundary m).ι) ×ₘ 𝟙 (sJoin (Δ[0] : SSet.{u}) K)) := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        apply congrArg sJoinBif.map
        apply Prod.ext
        · exact (leftCylinderEndpoint_naturality 0 (SSet.boundary m).ι).symm
        · simp
      rw [← Category.assoc (sJoinBif.map ((SSet.boundary m).ι ×ₘ 𝟙 _)), hcomm3, Category.assoc, hwL_left]
      dsimp only [uL_val]
      have hStep2 : sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ pushout.inr (leftCylinderEndpoint 1 K)
            (sJoinInr (Δ[0] : SSet.{u}) K)) ≫
          sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ sJoinInr (Δ[0] : SSet.{u}) (coneCylBase K)) ≫
          sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ (intervalProdConeIso K).hom) =
          sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ leftCylinderEndpoint 1 (sJoin (Δ[0] : SSet.{u}) K)) := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        apply congrArg sJoinBif.map
        apply Prod.ext
        · simp
        · change pushout.inr _ _ ≫ sJoinInr (Δ[0] : SSet.{u}) (coneCylBase K) ≫ (intervalProdConeIso K).hom = _
          rw [intervalProdConeIso_hom_inr_comp, pushout.inr_desc]
      have hStep2' := congrArg (· ≫ intervalJoinRight (∂Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) ≫ U') hStep2
      simp only [Category.assoc] at hStep2'
      rw [hStep2', ← Category.assoc (sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ _)),
        ← intervalJoin_w (∂Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K), Category.assoc]⟩
  have hLiftR : HasLiftingProperty (SSet.boundary m).ι
      (simplicialOvercategoryRestrict (p := H) (r := d) (sJoinInr (Δ[0] : SSet.{u}) (coneCylBase K)) rfl) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hH_triv
    exact hH_triv _ inferInstance
  obtain ⟨⟨lR⟩⟩ := hLiftR.sq_hasLift hsqR
  let wR_cone := sOverEquiv H (Δ[m] : SSet.{u}) lR.l
  let wR : sJoin (Δ[m] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ sJoin (Δ[0] : SSet.{u}) K) ⟶ C :=
    sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ (intervalProdConeIso K).inv) ≫ wR_cone.val
  -- Check `wL` and `wR` agree on `Δ[m] ⋆ (Δ⁰ ⋆ K)` and glue via `intervalProdJoin_isPushout`:
  have hw_compat : sJoinBif.map (leftCylinderEndpoint 0 (Δ[m] : SSet.{u}) ×ₘ 𝟙 (sJoin (Δ[0] : SSet.{u}) K)) ≫
      wL.val =
      sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ leftCylinderEndpoint 1 (sJoin (Δ[0] : SSet.{u}) K)) ≫ wR := by
    have hr := congrArg (fun f ↦ (sOverEquiv d (Δ[m] : SSet.{u}) f).val) lR.fac_right
    rw [sOverEquiv_restrict, Equiv.apply_symm_apply] at hr
    dsimp only at hr
    have hInr_eq : sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ pushout.inr _ _) ≫ vR_val = vR_inr :=
      hPush_m.inr_desc _ _ _
    rw [show sJoinBif.map (leftCylinderEndpoint 0 (Δ[m] : SSet.{u}) ×ₘ 𝟙 (sJoin (Δ[0] : SSet.{u}) K)) ≫ wL.val = vR_inr from rfl,
      ← hInr_eq, ← hr]
    dsimp only [wR]
    rw [← Category.assoc (sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ pushout.inr _ _)),
      ← Category.assoc (sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ leftCylinderEndpoint 1 _)),
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1; apply congrArg sJoinBif.map
    apply Prod.ext
    · simp
    · change pushout.inr _ _ ≫ sJoinInr (Δ[0] : SSet.{u}) (coneCylBase K) =
        leftCylinderEndpoint 1 (sJoin (Δ[0] : SSet.{u}) K) ≫ (intervalProdConeIso K).inv
      rw [Iso.eq_comp_inv]
      have h2 := congrArg (pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
        (intervalProdConeIso_hom_inr_comp K)
      rw [pushout.inr_desc] at h2
      simpa only [Category.assoc] using h2
  let W' : (Δ[1] : SSet.{u}) ⊗ sJoin (Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) ⟶ C :=
    (intervalProdJoin_isPushout (Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K)).desc
      wL.val wR hw_compat
  let W : sJoin (Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    MonoidalClosed.curry W'
  have hW_inr : sJoinInr (Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) ≫ W = q := by
    rw [← MonoidalClosed.curry_uncurry (sJoinInr (Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) ≫ W),
      ← MonoidalClosed.curry_uncurry q]
    congr 1
    dsimp only [W]
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    have hinr : ((Δ[1] : SSet.{u}) ◁ sJoinInr (Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K)) =
        sJoinInr (Δ[m] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ sJoin (Δ[0] : SSet.{u}) K) ≫
          intervalJoinRight (Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [intervalJoinRight, Category.assoc, lift_fst, whiskerLeft_fst]
        rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
          Category.assoc, ← Category.assoc (sJoinInr _ _),
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        have hσ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
            stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
        rw [hσ, Category.comp_id]
      · simp only [intervalJoinRight, Category.assoc, lift_snd, whiskerLeft_snd]
        rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
    rw [hinr, Category.assoc,
      (intervalProdJoin_isPushout (Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K)).inr_desc]
    dsimp only [wR]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, wR_cone.property]
    dsimp only [H]
    rw [Iso.inv_hom_id_assoc]
  refine ⟨⟨{ l := (sOverEquiv q (Δ[m] : SSet.{u})).symm ⟨W, hW_inr⟩
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · apply (sOverEquiv q (∂Δ[m] : SSet.{u})).injective
    apply Subtype.ext
    rw [sOverEquiv_naturality, Equiv.apply_symm_apply]
    rw [← MonoidalClosed.curry_uncurry (sJoinBif.map ((SSet.boundary m).ι ×ₘ 𝟙 (sJoin (Δ[0] : SSet.{u}) K)) ≫ W),
      ← MonoidalClosed.curry_uncurry U.val]
    congr 1
    dsimp only [W]
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply (intervalProdJoin_isPushout (∂Δ[m] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K)).hom_ext
    · rw [← Category.assoc, ← intervalJoinLeft_naturality (SSet.boundary m).ι (𝟙 (sJoin (Δ[0] : SSet.{u}) K)),
        Category.assoc, (intervalProdJoin_isPushout _ _).inl_desc, hwL_left]
    · rw [← Category.assoc, ← intervalJoinRight_naturality (SSet.boundary m).ι (𝟙 (sJoin (Δ[0] : SSet.{u}) K)),
        Category.assoc, (intervalProdJoin_isPushout _ _).inr_desc]
      dsimp only [wR]
      have hcomm : sJoinBif.map ((SSet.boundary m).ι ×ₘ 𝟙 ((Δ[1] : SSet.{u}) ⊗ sJoin (Δ[0] : SSet.{u}) K)) ≫
          sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ (intervalProdConeIso K).inv) =
          sJoinBif.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ (intervalProdConeIso K).inv) ≫
          sJoinBif.map ((SSet.boundary m).ι ×ₘ 𝟙 (sJoin (Δ[0] : SSet.{u}) (coneCylBase K))) := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        apply congrArg sJoinBif.map; apply Prod.ext <;> simp
      rw [← Category.assoc, whiskerLeft_id, hcomm, Category.assoc]
      have hlR := congrArg (fun f ↦ (sOverEquiv H (∂Δ[m] : SSet.{u}) f).val) lR.fac_left
      rw [sOverEquiv_naturality, Equiv.apply_symm_apply] at hlR
      dsimp only at hlR
      rw [hlR]
      dsimp only [uR_val]
      rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
        Category.id_comp, Iso.inv_hom_id, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  · apply (sOverEquiv p (Δ[m] : SSet.{u})).injective
    apply Subtype.ext
    rw [sOverEquiv_restrict, Equiv.apply_symm_apply]
    rw [← MonoidalClosed.curry_uncurry (sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ sJoinInr (Δ[0] : SSet.{u}) K) ≫ W),
      ← MonoidalClosed.curry_uncurry V.val]
    congr 1
    dsimp only [W]
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply (intervalProdJoin_isPushout (Δ[m] : SSet.{u}) K).hom_ext
    · rw [← Category.assoc, ← intervalJoinLeft_naturality (𝟙 (Δ[m] : SSet.{u})) (sJoinInr (Δ[0] : SSet.{u}) K),
        Category.assoc, (intervalProdJoin_isPushout _ _).inl_desc]
      have h1 : (Δ[1] : SSet.{u}) ◁ 𝟙 (Δ[m] : SSet.{u}) = 𝟙 ((Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})) := by
        simp
      rw [h1, hwL_right]
    · rw [← Category.assoc, ← intervalJoinRight_naturality (𝟙 (Δ[m] : SSet.{u})) (sJoinInr (Δ[0] : SSet.{u}) K),
        Category.assoc, (intervalProdJoin_isPushout _ _).inr_desc]
      dsimp only [wR]
      have hhr := congrArg (fun f ↦ (sOverEquiv d (Δ[m] : SSet.{u}) f).val) lR.fac_right
      rw [sOverEquiv_restrict, Equiv.apply_symm_apply] at hhr
      dsimp only at hhr
      have hInl_eq : sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ pushout.inl _ _) ≫ vR_val = vR_inl :=
        hPush_m.inl_desc _ _ _
      change _ = vR_inl
      rw [← hInl_eq, ← hhr, ← Category.assoc (sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ _)),
        ← Category.assoc (sJoinBif.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ pushout.inl _ _)),
        ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 1; apply congrArg sJoinBif.map
      apply Prod.ext
      · simp
      · change ((Δ[1] : SSet.{u}) ◁ sJoinInr (Δ[0] : SSet.{u}) K) ≫ (intervalProdConeIso K).inv =
          pushout.inl _ _ ≫ sJoinInr (Δ[0] : SSet.{u}) (coneCylBase K)
        rw [Iso.comp_inv_eq]
        have h2 := congrArg (pushout.inl (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
          (intervalProdConeIso_hom_inr_comp K)
        rw [pushout.inl_desc] at h2
        simpa only [Category.assoc] using h2.symm

/-- If a quasicategory `C` admits `K`-indexed limits, then any diagram `p : K ⟶ Fun(Δ¹, C)`
admits a cone `q' : Δ⁰ ⋆ K ⟶ Fun(Δ¹, C)` which is a limit diagram in `Fun(Δ¹, C)` and whose
endpoint evaluations `q' ≫ ev₀` and `q' ≫ ev₁` are limit diagrams in `C`. -/
theorem exists_pointwiseLimitDiagram_arrow {K C : SSet.{u}} [C.Quasicategory]
    (hLim : ∀ (r : K ⟶ C), ∃ c : sJoin (Δ[0] : SSet.{u}) K ⟶ C,
      sJoinInr (Δ[0] : SSet.{u}) K ≫ c = r ∧
      IsLimitDiagram (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C))
    (p : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    ∃ q' : sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      sJoinInr (Δ[0] : SSet.{u}) K ≫ q' = p ∧
      IsLimitDiagram (q' ≫ arrowEndpoint C 0 : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) ∧
      IsLimitDiagram (q' ≫ arrowEndpoint C 1 : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) ∧
      IsLimitDiagram (q' : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) := by
  obtain ⟨c0, hc0_eq, hc0_lim⟩ := hLim (p ≫ arrowEndpoint C 0)
  obtain ⟨c1, hc1_eq, hc1_lim⟩ := hLim (p ≫ arrowEndpoint C 1)
  let d : coneCylBase K ⟶ C :=
    pushout.desc (MonoidalClosed.uncurry p) c1 (by
      rw [← curry_arrowEndpoint, MonoidalClosed.curry_uncurry, hc1_eq])
  have hd_inr : pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ d = c1 :=
    pushout.inr_desc _ _ _
  have hd_inl : pushout.inl (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ d =
      MonoidalClosed.uncurry p :=
    pushout.inl_desc _ _ _
  have hd_zero : (leftCylinderEndpoint 0 K ≫ pushout.inl (leftCylinderEndpoint 1 K)
      (sJoinInr (Δ[0] : SSet.{u}) K)) ≫ d = p ≫ arrowEndpoint C 0 := by
    rw [Category.assoc, hd_inl, ← curry_arrowEndpoint, MonoidalClosed.curry_uncurry]
  have hπ := trivialKanFibrations_coneCylBase_restrict_zero d (isLimitDiagram_of_eq hd_inr.symm hc1_lim)
  let π : simplicialOvercategory d ⟶ simplicialOvercategory (p ≫ arrowEndpoint C 0) :=
    simplicialOvercategoryRestrict (p := d) (r := p ≫ arrowEndpoint C 0)
      (leftCylinderEndpoint 0 K ≫ pushout.inl (leftCylinderEndpoint 1 K)
        (sJoinInr (Δ[0] : SSet.{u}) K)) hd_zero
  have hπ_triv : trivialKanFibrations π :=
    trivialKanFibrations_simplicialOvercategoryRestrict_of_eq _ hd_zero hπ
  let v0 : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (p ≫ arrowEndpoint C 0) :=
    (sOverEquiv (p ≫ arrowEndpoint C 0) (Δ[0] : SSet.{u})).symm ⟨c0, hc0_eq⟩
  have hsq : CommSq (initial.to (simplicialOvercategory d)) (initial.to (Δ[0] : SSet.{u})) π v0 :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have hLift : HasLiftingProperty (initial.to (Δ[0] : SSet.{u})) π := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hπ_triv
    exact hπ_triv _ inferInstance
  obtain ⟨⟨l⟩⟩ := hLift.sq_hasLift hsq
  let H' := sOverEquiv d (Δ[0] : SSet.{u}) l.l
  let q' : sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    MonoidalClosed.curry ((intervalProdConeIso K).inv ≫ H'.val)
  have hq'_inr : sJoinInr (Δ[0] : SSet.{u}) K ≫ q' = p := by
    rw [← MonoidalClosed.curry_uncurry (sJoinInr (Δ[0] : SSet.{u}) K ≫ q'),
      ← MonoidalClosed.curry_uncurry p]
    congr 1
    dsimp only [q']
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    have h2 := congrArg (pushout.inl (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
      (intervalProdConeIso_hom_inr_comp K)
    rw [pushout.inl_desc] at h2
    rw [← h2, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, H'.property, hd_inl]
  have hq'_0 : q' ≫ arrowEndpoint C 0 = c0 := by
    dsimp only [q']
    rw [curry_arrowEndpoint, ← intervalProdConeIso_hom_leftEndpoint_zero, Category.assoc,
      Iso.hom_inv_id_assoc]
    have hf := congrArg (fun f ↦ (sOverEquiv (p ≫ arrowEndpoint C 0) (Δ[0] : SSet.{u}) f).val)
      l.fac_right
    rwa [sOverEquiv_restrict, Equiv.apply_symm_apply] at hf
  have hq'_1 : q' ≫ arrowEndpoint C 1 = c1 := by
    dsimp only [q']
    rw [curry_arrowEndpoint]
    have h2 := congrArg (pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
      (intervalProdConeIso_hom_inr_comp K)
    rw [pushout.inr_desc] at h2
    rw [← h2, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, H'.property, hd_inr]
  have h0_lim : IsLimitDiagram (q' ≫ arrowEndpoint C 0 : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :=
    isLimitDiagram_of_eq hq'_0.symm hc0_lim
  have h1_lim : IsLimitDiagram (q' ≫ arrowEndpoint C 1 : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :=
    isLimitDiagram_of_eq hq'_1.symm hc1_lim
  exact ⟨q', hq'_inr, h0_lim, h1_lim, isLimitDiagram_arrow_of_eval q' h0_lim h1_lim⟩

/-- Any two final vertices in a simplicial set `B` are connected by mutually inverse edges
witnessed by 2-simplices. -/
theorem exists_homotopyEquiv_of_isFinal {B : SSet.{u}} {x y : B _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsFinal B x)
    (hy : LeanFormalizations.Quasicategories.IsFinal B y) :
    ∃ (e e' : (Δ[1] : SSet.{u}) ⟶ B) (σ τ : (Δ[2] : SSet.{u}) ⟶ B),
      stdSimplex.δ (2 : Fin 3) ≫ σ = e ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = e' ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.const x ∧
      stdSimplex.δ (2 : Fin 3) ≫ τ = e' ∧
      stdSimplex.δ (0 : Fin 3) ≫ τ = e ∧
      stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.const y := by
  obtain ⟨eRaw, he0, he1⟩ := hy.exists_hom x
  obtain ⟨e'Raw, he'0, he'1⟩ := hx.exists_hom y
  let e : (Δ[1] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm eRaw
  let e' : (Δ[1] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm e'Raw
  -- Helper: given a final vertex `v` and edges `c : u → w`, `a : w → v`, `b : u → v`,
  -- lift `c` along the trivial Kan fibration `B_{/v} ⟶ B` with endpoints `b` and `a`!
  have hFill : ∀ (u w v : B _⦋0⦌) (a b c : (Δ[1] : SSet.{u}) ⟶ B),
      stdSimplex.δ (1 : Fin 2) ≫ c = SSet.const u →
      stdSimplex.δ (0 : Fin 2) ≫ c = SSet.const w →
      stdSimplex.δ (1 : Fin 2) ≫ a = SSet.const w →
      stdSimplex.δ (0 : Fin 2) ≫ a = SSet.const v →
      stdSimplex.δ (1 : Fin 2) ≫ b = SSet.const u →
      stdSimplex.δ (0 : Fin 2) ≫ b = SSet.const v →
      LeanFormalizations.Quasicategories.IsFinal B v →
      ∃ s : (Δ[2] : SSet.{u}) ⟶ B,
        stdSimplex.δ (0 : Fin 3) ≫ s = a ∧
        stdSimplex.δ (1 : Fin 3) ≫ s = b ∧
        stdSimplex.δ (2 : Fin 3) ≫ s = c := by
    intro u w v a b c hc0 hc1 ha0 ha1 hb0 hb1 hv
    let pv : (Δ[0] : SSet.{u}) ⟶ B := SSet.const v
    have hπ : trivialKanFibrations (simplicialOvercategoryProjection pv) :=
      (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection v).1 hv
    have hinr00 : (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    have hinl00 : (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
    let vb : (simplicialOvercategory pv) _⦋0⦌ :=
      (sOverVertexEquiv pv).symm
        ⟨(sJoinStdIso 0 0).hom ≫ b, by
          rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, hinr00]
          exact hb1⟩
    let va : (simplicialOvercategory pv) _⦋0⦌ :=
      (sOverVertexEquiv pv).symm
        ⟨(sJoinStdIso 0 0).hom ≫ a, by
          rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, hinr00]
          exact ha1⟩
    have hπ_vb : (simplicialOvercategoryProjection pv).app (op ⦋0⦌) vb = u := by
      have h := congrArg (fun m ↦ SSet.yonedaEquiv m)
        (show SSet.yonedaEquiv.symm vb ≫ simplicialOvercategoryProjection pv = SSet.const u by
          rw [← sOverEquiv_projection]
          have hval : (sOverEquiv pv (Δ[0] : SSet.{u}) (SSet.yonedaEquiv.symm vb)).val =
              (sJoinStdIso 0 0).hom ≫ b := by
            rw [← sOverVertexEquiv_apply_val]
            exact congrArg Subtype.val ((sOverVertexEquiv pv).apply_symm_apply _)
          rw [hval, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, hinl00]
          exact hb0)
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] using h
    have hπ_va : (simplicialOvercategoryProjection pv).app (op ⦋0⦌) va = w := by
      have h := congrArg (fun m ↦ SSet.yonedaEquiv m)
        (show SSet.yonedaEquiv.symm va ≫ simplicialOvercategoryProjection pv = SSet.const w by
          rw [← sOverEquiv_projection]
          have hval : (sOverEquiv pv (Δ[0] : SSet.{u}) (SSet.yonedaEquiv.symm va)).val =
              (sJoinStdIso 0 0).hom ≫ a := by
            rw [← sOverVertexEquiv_apply_val]
            exact congrArg Subtype.val ((sOverVertexEquiv pv).apply_symm_apply _)
          rw [hval, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, hinl00]
          exact ha0)
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] using h
    -- Construct `bd1 : ∂Δ[1] ⟶ B_{/v}` sending `0 ↦ vb` and `1 ↦ va`:
    have hconst : ∀ (m : ℕ) (s : (∂Δ[1] : SSet.{u}) _⦋m⦌) (i : Fin (m + 1)),
        s.val i = s.val 0 := by
      intro m s i
      have hmem : ¬ Function.Surjective s.val := by
        obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s.val).1 s.property
        intro hsurj
        exact hj (hsurj j)
      by_contra hne
      apply hmem
      intro t
      fin_cases t
      · by_cases h0 : s.val 0 = 0
        · exact ⟨0, h0⟩
        · have h1 : s.val 0 = 1 := by
            have hlt : (s.val 0).val < 2 := (s.val 0).isLt
            have : (s.val 0).val ≠ 0 := fun hz ↦ h0 (Fin.ext hz)
            exact Fin.ext (show (s.val 0).val = 1 by omega)
          have hi0 : s.val i = 0 := by
            have hlt : (s.val i).val < 2 := (s.val i).isLt
            have : (s.val i).val ≠ 1 := fun h1' ↦
              hne ((Fin.ext h1' : s.val i = 1).trans h1.symm)
            exact Fin.ext (show (s.val i).val = 0 by omega)
          exact ⟨i, hi0⟩
      · by_cases h0 : s.val 0 = 1
        · exact ⟨0, h0⟩
        · have h1 : s.val 0 = 0 := by
            have hlt : (s.val 0).val < 2 := (s.val 0).isLt
            have : (s.val 0).val ≠ 1 := fun hz ↦ h0 (Fin.ext hz)
            exact Fin.ext (show (s.val 0).val = 0 by omega)
          have hi1 : s.val i = 1 := by
            have hlt : (s.val i).val < 2 := (s.val i).isLt
            have : (s.val i).val ≠ 0 := fun h0' ↦
              hne ((Fin.ext h0' : s.val i = 0).trans h1.symm)
            exact Fin.ext (show (s.val i).val = 1 by omega)
          exact ⟨i, hi1⟩
    let bd1 : (∂Δ[1] : SSet.{u}) ⟶ simplicialOvercategory pv :=
      { app := fun ⟨⟨m⟩⟩ ↦ TypeCat.ofHom fun s ↦
          if s.val 0 = 0 then (SSet.const vb : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋m⦌) s.val
          else (SSet.const va : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋m⦌) s.val
        naturality := fun ⟨⟨m₁⟩⟩ ⟨⟨m₂⟩⟩ φ ↦ by
          ext s
          change (if s.val (φ.unop.toOrderHom 0) = 0 then _ else _) =
            (simplicialOvercategory pv).map φ (if s.val 0 = 0 then _ else _)
          rw [hconst m₁ s (φ.unop.toOrderHom 0)]
          split_ifs with h0
          · exact ConcreteCategory.congr_hom ((SSet.const vb : (Δ[1] : SSet.{u}) ⟶ _).naturality φ) s.val
          · exact ConcreteCategory.congr_hom ((SSet.const va : (Δ[1] : SSet.{u}) ⟶ _).naturality φ) s.val }
    have hsq : CommSq bd1 (SSet.boundary 1).ι (simplicialOvercategoryProjection pv) c := ⟨by
      apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro s
      change (simplicialOvercategoryProjection pv).app (op ⦋m⦌)
          (if s.val 0 = 0 then (SSet.const vb : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋m⦌) s.val
           else (SSet.const va : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋m⦌) s.val) =
        c.app (op ⦋m⦌) s.val
      split_ifs with h0
      · have hs : s.val = (stdSimplex.δ (1 : Fin 2)).app (op ⦋m⦌) (stdSimplex.const 0 0 (op ⦋m⦌)) := by
          apply stdSimplex.ext; intro i; rw [hconst m s i, h0]; rfl
        rw [hs]
        have hcomp : c.app (op ⦋m⦌) ((stdSimplex.δ (1 : Fin 2)).app (op ⦋m⦌) (stdSimplex.const 0 0 (op ⦋m⦌))) =
            (SSet.const u : (Δ[0] : SSet.{u}) ⟶ B).app (op ⦋m⦌) (stdSimplex.const 0 0 (op ⦋m⦌)) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hc0 (op ⦋m⦌)) (stdSimplex.const 0 0 (op ⦋m⦌))
        rw [hcomp]
        have hπc : (SSet.const vb : (Δ[1] : SSet.{u}) ⟶ _) ≫ simplicialOvercategoryProjection pv =
            SSet.const u := by rw [SSet.const_comp, hπ_vb]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hπc (op ⦋m⦌)) _
      · have h1 : s.val 0 = 1 := by
          have hlt : (s.val 0).val < 2 := (s.val 0).isLt
          have : (s.val 0).val ≠ 0 := fun hz ↦ h0 (Fin.ext hz)
          exact Fin.ext (show (s.val 0).val = 1 by omega)
        have hs : s.val = (stdSimplex.δ (0 : Fin 2)).app (op ⦋m⦌) (stdSimplex.const 0 0 (op ⦋m⦌)) := by
          apply stdSimplex.ext; intro i; rw [hconst m s i, h1]; rfl
        rw [hs]
        have hcomp : c.app (op ⦋m⦌) ((stdSimplex.δ (0 : Fin 2)).app (op ⦋m⦌) (stdSimplex.const 0 0 (op ⦋m⦌))) =
            (SSet.const w : (Δ[0] : SSet.{u}) ⟶ B).app (op ⦋m⦌) (stdSimplex.const 0 0 (op ⦋m⦌)) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hc1 (op ⦋m⦌)) (stdSimplex.const 0 0 (op ⦋m⦌))
        rw [hcomp]
        have hπc : (SSet.const va : (Δ[1] : SSet.{u}) ⟶ _) ≫ simplicialOvercategoryProjection pv =
            SSet.const w := by rw [SSet.const_comp, hπ_va]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hπc (op ⦋m⦌)) _⟩
    have hLift : HasLiftingProperty (SSet.boundary 1).ι (simplicialOvercategoryProjection pv) := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at hπ
      exact hπ _ inferInstance
    obtain ⟨⟨l⟩⟩ := hLift.sq_hasLift hsq
    let s : (Δ[2] : SSet.{u}) ⟶ B :=
      (sJoinStdIso 1 0).inv ≫ (sOverEquiv pv (Δ[1] : SSet.{u}) l.l).val
    have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ s = c := by
      dsimp only [s, sJoinStdIso]
      have hd2 : stdSimplex.δ.{u} (2 : Fin 3) = stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
      rw [hd2, ← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
        Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
        Iso.hom_inv_id, Category.comp_id, sOverEquiv_projection, l.fac_right]
    have hbd_pt : ∀ (j : Fin 2),
        stdSimplex.δ j ≫ l.l = SSet.yonedaEquiv.symm (if j = 1 then vb else va) := by
      intro j
      let liftδ : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}) :=
        SSet.Subcomplex.lift (stdSimplex.δ j) (by
          rintro ⟨⟨r⟩⟩ y hy
          obtain ⟨z, rfl⟩ := hy
          exact (SSet.mem_boundary_iff_notMem_range _).2 ⟨j, fun ⟨k, hk⟩ ↦
            Fin.succAbove_ne j (z k) hk⟩)
      have hf : stdSimplex.δ j ≫ l.l = liftδ ≫ (SSet.boundary 1).ι ≫ l.l := by
        rw [← Category.assoc, SSet.Subcomplex.lift_ι]
      rw [hf, l.fac_left]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hconst0 : ∀ (z : (simplicialOvercategory pv) _⦋0⦌) (y : (Δ[1] : SSet.{u}) _⦋0⦌),
          (SSet.const z : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋0⦌) y = z := fun z y ↦ by
        have h := congrArg (fun m ↦ SSet.yonedaEquiv m)
          (SSet.comp_const (SSet.yonedaEquiv.symm y : (Δ[0] : SSet.{u}) ⟶ Δ[1]) z)
        simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] using h
      have hval : (SSet.yonedaEquiv liftδ).val 0 = j.succAbove 0 := rfl
      change (if (SSet.yonedaEquiv liftδ).val 0 = 0 then
          (SSet.const vb : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋0⦌) (SSet.yonedaEquiv liftδ).val
        else (SSet.const va : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋0⦌) (SSet.yonedaEquiv liftδ).val) =
        if j = 1 then vb else va
      rw [hval]
      fin_cases j
      · exact hconst0 va _
      · exact hconst0 vb _
    have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ s = a := by
      dsimp only [s]
      have hd0 : stdSimplex.δ.{u} (0 : Fin 3) =
          (sJoinStdIso 0 0).inv ≫ sJoinBif.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (sJoinStdIso 1 0).hom := by
        rw [Iso.eq_inv_comp]
        apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
        · rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
            ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
            Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        · rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
            ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
            Category.id_comp, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
      rw [hd0, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      have hnat := sOverEquiv_naturality pv (stdSimplex.δ (0 : Fin 2)) l.l
      rw [← hnat, hbd_pt 0]
      simp only [Fin.zero_ne_one, ↓reduceIte]
      rw [← sOverVertexEquiv_apply_val, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
    have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ s = b := by
      dsimp only [s]
      have hd1 : stdSimplex.δ.{u} (1 : Fin 3) =
          (sJoinStdIso 0 0).inv ≫ sJoinBif.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (sJoinStdIso 1 0).hom := by
        rw [Iso.eq_inv_comp]
        apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
        · rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
            ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
            Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        · rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
            ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
            Category.id_comp, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
      rw [hd1, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      have hnat := sOverEquiv_naturality pv (stdSimplex.δ (1 : Fin 2)) l.l
      rw [← hnat, hbd_pt 1]
      simp only [↓reduceIte]
      rw [← sOverVertexEquiv_apply_val, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
    exact ⟨s, hδ0, hδ1, hδ2⟩
  have he0' : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact he0
  have he1' : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact he1
  have he'0' : stdSimplex.δ (1 : Fin 2) ≫ e' = SSet.const y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact he'0
  have he'1' : stdSimplex.δ (0 : Fin 2) ≫ e' = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact he'1
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := hFill x y x e' (SSet.const x) e he0' he1' he'0' he'1'
    (SSet.comp_const _ _) (SSet.comp_const _ _) hx
  obtain ⟨τ, hτ0, hτ1, hτ2⟩ := hFill y x y e (SSet.const y) e' he'0' he'1' he0' he1'
    (SSet.comp_const _ _) (SSet.comp_const _ _) hy
  exact ⟨e, e', σ, τ, hσ2, hσ0, hσ1, hτ2, hτ0, hτ1⟩

/-! ## Section 3: Skeletal induction for overcategory fibers along `Δ¹ ⊗ K` -/

section FiberIntervalInduction

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

/-- The inclusion of the initial vertex `0` into any standard `n`-simplex is left anodyne. -/
theorem leftAnodyneExtensions_firstVertex (n : ℕ) :
    leftAnodyneExtensions (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) := by
  cases n with
  | zero =>
    have hid : (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) =
        𝟙 (Δ[0] : SSet.{u}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [hid]
    exact fun _ _ _ _ ↦ inferInstance
  | succ k =>
    have h0k : 0 + k + 1 = k + 1 := Nat.zero_add (k + 1)
    let e0 : (Δ[0 + k + 1] : SSet.{u}) ≅ Δ[k + 1] :=
      stdSimplex.mapIso (eqToIso (congrArg SimplexCategory.mk h0k))
    have heqVal : ∀ (n m : ℕ) (hnm : n = m) (i : Fin (n + 1)),
        ((eqToHom (congrArg SimplexCategory.mk hnm)).toOrderHom i : ℕ) = i.val := by
      rintro n _ rfl i; rfl
    have hfac : (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) : (Δ[0] : SSet.{u}) ⟶ Δ[k + 1]) =
        sJoinInl (Δ[0] : SSet.{u}) Δ[k] ≫ (sJoinStdIso 0 k).hom ≫ e0.hom := by
      rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
      change stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← CategoryTheory.Functor.map_comp]
      congr 1
      apply SimplexCategory.Hom.ext
      ext i; fin_cases i
      change (0 : ℕ) = ((eqToHom (congrArg SimplexCategory.mk h0k)).toOrderHom
        ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋k⦌).toOrderHom 0) : ℕ)
      rw [heqVal (0 + k + 1) (k + 1) h0k, AugmentedSimplexCategory.inl'_eval]
      rfl
    rw [hfac]
    exact leftFibrations.llp.comp_mem _ _
      (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point (Δ[k] : SSet.{u}))
      (fun _ _ _ _ ↦ inferInstance)

private def isInitial_tensor_initial_local (A : SSet.{u}) :
    IsInitial (A ⊗ (⊥_ SSet.{u})) :=
  IsInitial.ofUniqueHom
    (fun Y ↦ (isColimitOfPreserves (MonoidalCategory.tensorLeft A) initialIsInitial).desc
      { pt := Y, ι := { app := fun j ↦ j.as.elim, naturality := fun j _ _ ↦ j.as.elim } })
    (fun Y m ↦ (isColimitOfPreserves (MonoidalCategory.tensorLeft A) initialIsInitial).uniq
      { pt := Y, ι := { app := fun j ↦ j.as.elim, naturality := fun j _ _ ↦ j.as.elim } } m
      (fun j ↦ j.as.elim))

private theorem leftAnodyneExtensions_whiskerLeft_local (K : SSet.{u}) {A B : SSet.{u}}
    (k : A ⟶ B) (hk : leftAnodyneExtensions k) :
    leftAnodyneExtensions (K ◁ k) := by
  have hk' : IsLeftAnodyne k := fun _ _ p hp ↦
    hk p ((isLeftFibration_iff_leftFibrations p).1 hp)
  have hPP : IsLeftAnodyne (Arrow.mk k □ Arrow.mk (initial.to K)).hom :=
    isLeftAnodyne_pushoutProduct hk' (initial.to K)
  let hInitA := isInitial_tensor_initial_local A
  let hInitB := isInitial_tensor_initial_local B
  have hIsoInr : IsIso (pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K)) := by
    have : IsIso (k ▷ (⊥_ SSet.{u})) := ⟨⟨hInitB.to _, hInitA.hom_ext _ _, hInitB.hom_ext _ _⟩⟩
    exact (IsPushout.of_hasPushout _ _).isIso_inr_of_isIso
  let e : Arrow.mk (Arrow.mk k □ Arrow.mk (initial.to K)).hom ≅ Arrow.mk (K ◁ k) := by
    refine Arrow.isoMk ((asIso (pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K))).symm ≪≫ β_ A K)
      (β_ B K) ?_
    apply (cancel_epi (pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K))).1
    change (pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K) ≫
        (asIso (pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K))).inv ≫ (β_ A K).hom) ≫
        (K ◁ k) =
      (pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K) ≫
        (Arrow.mk k □ Arrow.mk (initial.to K)).hom) ≫ (β_ B K).hom
    have h1 : pushout.inr (k ▷ (⊥_ SSet.{u})) (A ◁ initial.to K) ≫
        (Arrow.mk k □ Arrow.mk (initial.to K)).hom = k ▷ K :=
      pushout.inr_desc _ _ _
    rw [h1, asIso_inv, IsIso.hom_inv_id_assoc]
    change (β_ A K).hom ≫ (𝟙 K ⊗ₘ k) = (k ⊗ₘ 𝟙 K) ≫ (β_ B K).hom
    exact (BraidedCategory.braiding_naturality_left k K).symm
  intro X S p hp
  have hLift : HasLiftingProperty (Arrow.mk k □ Arrow.mk (initial.to K)).hom p :=
    hPP p ((isLeftFibration_iff_leftFibrations p).2 hp)
  constructor
  intro f g sq
  have hw_hom : e.hom.left ≫ (K ◁ k) = (Arrow.mk k □ Arrow.mk (initial.to K)).hom ≫ e.hom.right :=
    e.hom.w
  have hsq' : CommSq (e.hom.left ≫ f) (Arrow.mk k □ Arrow.mk (initial.to K)).hom p (e.hom.right ≫ g) := ⟨by
    rw [Category.assoc, sq.w, ← Category.assoc, hw_hom, Category.assoc]⟩
  obtain ⟨⟨l⟩⟩ := hLift.sq_hasLift hsq'
  refine ⟨⟨{ l := e.inv.right ≫ l.l
             fac_left := by
               have hw : (K ◁ k) ≫ e.inv.right = e.inv.left ≫ (Arrow.mk k □ Arrow.mk (initial.to K)).hom :=
                 e.inv.w.symm
               rw [← Category.assoc, hw, Category.assoc, l.fac_left, ← Category.assoc]
               change (e.inv ≫ e.hom).left ≫ f = f
               rw [e.inv_hom_id]; exact Category.id_comp f
             fac_right := by
               rw [Category.assoc, l.fac_right, ← Category.assoc]
               change (e.inv ≫ e.hom).right ≫ g = g
               rw [e.inv_hom_id]; exact Category.id_comp g }⟩⟩

/-- Overcategory fiber restriction along a left anodyne morphism into a quasicategory is a
trivial Kan fibration. -/
theorem trivialKanFibrations_fiberRestrict_of_leftAnodyne {A B U : SSet.{u}} [U.Quasicategory]
    (i : A ⟶ B) (hi : leftAnodyneExtensions i) {p : B ⟶ U} {r : A ⟶ U} (h : i ≫ p = r)
    (x₀ : (Δ[0] : SSet.{u}) ⟶ U) :
    trivialKanFibrations (simplicialOvercategoryFiberRestrict i h x₀) := by
  have hOuter := (IsPullback.of_hasPullback (simplicialOvercategoryProjection p) x₀).flip
  have hRight := (IsPullback.of_hasPullback (simplicialOvercategoryProjection r) x₀).flip
  have hPb : IsPullback (simplicialOvercategoryFiberRestrict i h x₀)
      (pullback.fst (simplicialOvercategoryProjection p) x₀)
      (pullback.fst (simplicialOvercategoryProjection r) x₀)
      (simplicialOvercategoryRestrict i h) := by
    refine IsPullback.of_right ?_ (simplicialOvercategoryFiberRestrict_fst i h x₀) hRight
    simpa only [simplicialOvercategoryFiberRestrict_snd, simplicialOvercategoryRestrict_projection]
      using hOuter
  exact trivialKanFibrations.of_isPullback hPb.flip
    (trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne i hi h)

theorem fiberRestrict_congr {A B U : SSet.{u}} {p : B ⟶ U} {r : A ⟶ U}
    {i j : A ⟶ B} (hij : i = j) (hi : i ≫ p = r) (hj : j ≫ p = r)
    (x₀ : (Δ[0] : SSet.{u}) ⟶ U) :
    simplicialOvercategoryFiberRestrict i hi x₀ = simplicialOvercategoryFiberRestrict j hj x₀ := by
  subst hij; rfl

theorem trivialKanFibrations_fiberRestrict_congr {A B U : SSet.{u}}
    {p₁ p₂ : B ⟶ U} {r₁ r₂ : A ⟶ U} {i₁ i₂ : A ⟶ B}
    (hp : p₁ = p₂) (hr : r₁ = r₂) (hi : i₁ = i₂)
    (h₁ : i₁ ≫ p₁ = r₁) (h₂ : i₂ ≫ p₂ = r₂) (x₀ : (Δ[0] : SSet.{u}) ⟶ U)
    (ht : trivialKanFibrations (simplicialOvercategoryFiberRestrict i₁ h₁ x₀)) :
    trivialKanFibrations (simplicialOvercategoryFiberRestrict i₂ h₂ x₀) := by
  subst hp; subst hr; subst hi; exact ht

theorem fiberRestrict_comp {A B D U : SSet.{u}} {p : D ⟶ U} {q : B ⟶ U} {r : A ⟶ U}
    (i : A ⟶ B) (j : B ⟶ D) (hq : j ≫ p = q) (hr : i ≫ q = r) (hcomp : (i ≫ j) ≫ p = r)
    (x₀ : (Δ[0] : SSet.{u}) ⟶ U) :
    simplicialOvercategoryFiberRestrict j hq x₀ ≫ simplicialOvercategoryFiberRestrict i hr x₀ =
      simplicialOvercategoryFiberRestrict (i ≫ j) hcomp x₀ := by
  apply pullback.hom_ext
  · rw [Category.assoc, simplicialOvercategoryFiberRestrict_fst,
      simplicialOvercategoryFiberRestrict_fst_assoc, simplicialOvercategoryFiberRestrict_fst]
    congr 1
    apply (sOverEquiv r _).injective
    apply Subtype.ext
    rw [sOverEquiv_restrict, ← Category.id_comp (simplicialOvercategoryRestrict j hq),
      ← Category.id_comp (simplicialOvercategoryRestrict (i ≫ j) hcomp),
      sOverEquiv_restrict, sOverEquiv_restrict, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    apply congrArg (· ≫ _)
    apply congrArg sJoinBif.map
    apply Prod.ext <;> simp
  · rw [Category.assoc, simplicialOvercategoryFiberRestrict_snd,
      simplicialOvercategoryFiberRestrict_snd, simplicialOvercategoryFiberRestrict_snd]

theorem fiberRestrict_id {A U : SSet.{u}} (p : A ⟶ U) (x₀ : (Δ[0] : SSet.{u}) ⟶ U) :
    simplicialOvercategoryFiberRestrict (𝟙 A) (Category.id_comp p) x₀ =
      𝟙 (simplicialOvercategoryFiber p x₀) := by
  apply pullback.hom_ext
  · rw [simplicialOvercategoryFiberRestrict_fst, Category.id_comp]
    have h1 : simplicialOvercategoryRestrict (𝟙 A) (Category.id_comp p) =
        𝟙 (simplicialOvercategory p) := by
      apply (sOverEquiv p _).injective; apply Subtype.ext
      rw [← Category.id_comp (simplicialOvercategoryRestrict (𝟙 A) (Category.id_comp p)),
        sOverEquiv_restrict, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [h1, Category.comp_id]
  · rw [simplicialOvercategoryFiberRestrict_snd, Category.id_comp]

private theorem mono_leftCylinderEndpoint (i : Fin 2) (X : SSet.{u}) :
    Mono (leftCylinderEndpoint i X) := by
  have hsec : leftCylinderEndpoint i X ≫ snd (Δ[1] : SSet.{u}) X = 𝟙 X := by
    simp [leftCylinderEndpoint]
  exact mono_of_mono_fac hsec

private theorem isIso_toKanHomotopyCategory_of_trivialKan {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (hf : trivialKanFibrations f) :
    IsIso (toKanHomotopyCategory.map f) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms f hf)

/-- Simplex case of the fiber interval criterion: if the fiber restriction over the initial vertex
`0 ∈ Δ[n]` is a trivial Kan fibration, then the fiber restriction over all of `Δ[n]` is a trivial
Kan fibration. -/
private theorem trivialKanFibrations_fiberIntervalRestrict_simplex {U : SSet.{u}} [U.Quasicategory]
    (x₀ : (Δ[0] : SSet.{u}) ⟶ U) (n : ℕ) (H : (Δ[1] : SSet.{u}) ⊗ (Δ[n] : SSet.{u}) ⟶ U)
    (h0 : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict
        (p := ((Δ[1] : SSet.{u}) ◁ stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) ≫ H)
        (r := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) ≫ leftCylinderEndpoint 1 Δ[n] ≫ H)
        (leftCylinderEndpoint 1 (Δ[0] : SSet.{u}))
        (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀)) :
    trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := H) (r := leftCylinderEndpoint 1 Δ[n] ≫ H)
        (leftCylinderEndpoint 1 (Δ[n] : SSet.{u})) rfl x₀) := by
  let v0 : (Δ[0] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  let ηn := simplicialOvercategoryFiberRestrict (p := H) (r := leftCylinderEndpoint 1 Δ[n] ≫ H)
    (leftCylinderEndpoint 1 (Δ[n] : SSet.{u})) rfl x₀
  let η0 := simplicialOvercategoryFiberRestrict
    (p := ((Δ[1] : SSet.{u}) ◁ v0) ≫ H)
    (r := v0 ≫ leftCylinderEndpoint 1 Δ[n] ≫ H)
    (leftCylinderEndpoint 1 (Δ[0] : SSet.{u}))
    (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀
  let ρCyl := simplicialOvercategoryFiberRestrict (p := H) (r := ((Δ[1] : SSet.{u}) ◁ v0) ≫ H)
    ((Δ[1] : SSet.{u}) ◁ v0) rfl x₀
  let ρ1 := simplicialOvercategoryFiberRestrict (p := leftCylinderEndpoint 1 Δ[n] ≫ H)
    (r := v0 ≫ leftCylinderEndpoint 1 Δ[n] ≫ H) v0 rfl x₀
  have hsq : ηn ≫ ρ1 = ρCyl ≫ η0 := by
    rw [fiberRestrict_comp v0 (leftCylinderEndpoint 1 Δ[n]) rfl rfl (by rfl) x₀,
      fiberRestrict_comp (leftCylinderEndpoint 1 Δ[0]) ((Δ[1] : SSet.{u}) ◁ v0) rfl
        (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc])
        (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀]
    exact fiberRestrict_congr (leftCylinderEndpoint_naturality 1 v0).symm _ _ x₀
  have hρCyl_triv : trivialKanFibrations ρCyl :=
    trivialKanFibrations_fiberRestrict_of_leftAnodyne ((Δ[1] : SSet.{u}) ◁ v0)
      (leftAnodyneExtensions_whiskerLeft_local Δ[1] v0 (leftAnodyneExtensions_firstVertex n)) rfl x₀
  have hρ1_triv : trivialKanFibrations ρ1 :=
    trivialKanFibrations_fiberRestrict_of_leftAnodyne v0 (leftAnodyneExtensions_firstVertex n) rfl x₀
  have : (simplicialOvercategoryFiber H x₀).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ x₀
  have : (simplicialOvercategoryFiber (((Δ[1] : SSet.{u}) ◁ v0) ≫ H) x₀).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ x₀
  have : (simplicialOvercategoryFiber (leftCylinderEndpoint 1 Δ[n] ≫ H) x₀).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ x₀
  have : (simplicialOvercategoryFiber (v0 ≫ leftCylinderEndpoint 1 Δ[n] ≫ H) x₀).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ x₀
  have hIsoCyl : IsIso (toKanHomotopyCategory.map ρCyl) :=
    isIso_toKanHomotopyCategory_of_trivialKan ρCyl hρCyl_triv
  have hIso1 : IsIso (toKanHomotopyCategory.map ρ1) :=
    isIso_toKanHomotopyCategory_of_trivialKan ρ1 hρ1_triv
  have hIso0 : IsIso (toKanHomotopyCategory.map η0) :=
    isIso_toKanHomotopyCategory_of_trivialKan η0 h0
  have hIsoComp : IsIso (toKanHomotopyCategory.map ηn ≫ toKanHomotopyCategory.map ρ1) := by
    rw [← CategoryTheory.Functor.map_comp, hsq, CategoryTheory.Functor.map_comp]
    infer_instance
  have hIsoN : IsIso (toKanHomotopyCategory.map ηn) :=
    IsIso.of_isIso_comp_right (toKanHomotopyCategory.map ηn) (toKanHomotopyCategory.map ρ1)
  have hMono : Mono (leftCylinderEndpoint 1 (Δ[n] : SSet.{u})) := mono_leftCylinderEndpoint 1 Δ[n]
  have hRF : IsRightFibration ηn :=
    isRightFibration_simplicialOvercategoryFiberRestrict (leftCylinderEndpoint 1 Δ[n]) rfl x₀
  have hFib : Fibration ηn :=
    fibration_of_rightFibrations_of_kanComplex ηn ((isRightFibration_iff_rightFibrations ηn).1 hRF)
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact rlp_monomorphisms_of_fibration_of_isIso_toKanHomotopyCategory_map ηn hIsoN

/-- The contravariant diagram of strict overcategory fibers attached to a cocone of shapes. -/
private abbrev fiberDiagramOfCocone {J : Type*} [Category* J] {D : J ⥤ SSet.{u}}
    (c : Cocone D) {U : SSet.{u}} (p : c.pt ⟶ U) (x₀ : (Δ[0] : SSet.{u}) ⟶ U) :
    Jᵒᵖ ⥤ SSet.{u} where
  obj j := simplicialOvercategoryFiber (c.ι.app j.unop ≫ p) x₀
  map f := simplicialOvercategoryFiberRestrict (D.map f.unop)
    (by rw [← Category.assoc, c.w]) x₀
  map_id j := (fiberRestrict_congr (D.map_id j.unop) _ (Category.id_comp _) x₀).trans
    (fiberRestrict_id _ x₀)
  map_comp f g := (fiberRestrict_congr (D.map_comp g.unop f.unop) _
    (by rw [Category.assoc, ← Category.assoc (D.map f.unop), c.w, ← Category.assoc, c.w]) x₀).trans
    (fiberRestrict_comp (D.map g.unop) (D.map f.unop) (by rw [← Category.assoc, c.w])
      (by rw [← Category.assoc, c.w]) _ x₀).symm

/-- Strict overcategory fibers at a fixed vertex send ANY small colimit cocone of diagram shapes
to a limit cone in `SSet`. -/
private abbrev fiberConeOfCocone {J : Type*} [Category* J] {D : J ⥤ SSet.{u}}
    (c : Cocone D) {U : SSet.{u}} (p : c.pt ⟶ U) (x₀ : (Δ[0] : SSet.{u}) ⟶ U) :
    Cone (fiberDiagramOfCocone c p x₀) where
  pt := simplicialOvercategoryFiber p x₀
  π :=
    { app := fun j ↦ simplicialOvercategoryFiberRestrict (c.ι.app j.unop) rfl x₀
      naturality := fun j k f ↦ by
        dsimp only [fiberDiagramOfCocone, Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.id_comp, fiberRestrict_comp (D.map f.unop) (c.ι.app j.unop) rfl
          (by rw [← Category.assoc, c.w]) (by rw [c.w]) x₀]
        exact fiberRestrict_congr (c.w f.unop).symm _ _ x₀ }

private noncomputable def sFiberEquiv {K U : SSet.{u}} (q : K ⟶ U)
    (x₀ : (Δ[0] : SSet.{u}) ⟶ U) (T : SSet.{u}) :
    (T ⟶ simplicialOvercategoryFiber q x₀) ≃
      { a : sJoin T K ⟶ U // sJoinInl T K ≫ a = toPt T ≫ x₀ ∧ sJoinInr T K ≫ a = q } :=
  simplicialOvercategoryFiberHomEquiv q x₀ T

private theorem sFiberEquiv_restrict {A B U : SSet.{u}} {pB : B ⟶ U} {pA : A ⟶ U}
    (i : A ⟶ B) (hi : i ≫ pB = pA) (x₀ : (Δ[0] : SSet.{u}) ⟶ U)
    {T : SSet.{u}} (g : T ⟶ simplicialOvercategoryFiber pB x₀) :
    (sFiberEquiv pA x₀ T (g ≫ simplicialOvercategoryFiberRestrict i hi x₀)).val =
      sJoinBif.map (𝟙 T ×ₘ i) ≫ (sFiberEquiv pB x₀ T g).val :=
  simplicialOvercategoryFiberHomEquiv_restrict i hi x₀ g

private noncomputable def isLimit_fiberConeOfCocone {J : Type*} [Category* J] [Small.{u} J]
    {D : J ⥤ SSet.{u}} (c : Cocone D) (hc : IsColimit c) {U : SSet.{u}}
    (p : c.pt ⟶ U) (x₀ : (Δ[0] : SSet.{u}) ⟶ U) :
    IsLimit (fiberConeOfCocone c p x₀) := by
  let mkCoc (s : Cone (fiberDiagramOfCocone c p x₀)) :
      Cocone (D ⋙ LeanFormalizations.Quasicategories.simplicialJoinUnderLeft s.pt) :=
    { pt := Under.mk (toPt s.pt ≫ x₀)
      ι :=
        { app := fun j ↦ Under.homMk (sFiberEquiv _ x₀ s.pt (s.π.app (op j))).val
            (sFiberEquiv _ x₀ s.pt (s.π.app (op j))).property.1
          naturality := fun j k f ↦ by
            apply CommaMorphism.ext
            · rfl
            · dsimp only [Functor.comp_obj, Functor.comp_map, Under.homMk_right,
                Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
              have hw := congrArg (fun g ↦ (sFiberEquiv _ x₀ s.pt g).val) (s.w f.op)
              change sJoinBif.map (𝟙 s.pt ×ₘ D.map f) ≫ (sFiberEquiv _ x₀ s.pt (s.π.app (op k))).val =
                (sFiberEquiv _ x₀ s.pt (s.π.app (op j))).val
              rw [← sFiberEquiv_restrict (T := s.pt) (D.map f) (by rw [← Category.assoc, c.w]) x₀
                (s.π.app (op k))]
              exact hw } }
  let hcT (T : SSet.{u}) :
      IsColimit ((LeanFormalizations.Quasicategories.simplicialJoinUnderLeft T).mapCocone c) := by
    have : PreservesColimitsOfShape J (LeanFormalizations.Quasicategories.simplicialJoinUnderLeft T) :=
      LeanFormalizations.Quasicategories.simplicialJoinUnderLeft_preservesColimitsOfShape T J
    exact isColimitOfPreserves _ hc
  refine IsLimit.mk (fun s ↦ ?_) (fun s j ↦ ?_) (fun s m hm ↦ ?_)
  · let lUnder := (hcT s.pt).desc (mkCoc s)
    let lR : sJoin s.pt c.pt ⟶ U := lUnder.right
    have hInr : sJoinInr s.pt c.pt ≫ lR = p := by
      apply hc.hom_ext
      intro j
      have hnat : c.ι.app j ≫ sJoinInr s.pt c.pt =
          sJoinInr s.pt (D.obj j) ≫ sJoinBif.map (𝟙 s.pt ×ₘ c.ι.app j) :=
        (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 s.pt) (c.ι.app j)).symm
      rw [← Category.assoc (c.ι.app j), hnat, Category.assoc]
      have hfac : sJoinBif.map (𝟙 s.pt ×ₘ c.ι.app j) ≫ lR =
          (sFiberEquiv _ x₀ s.pt (s.π.app (op j))).val :=
        congrArg Under.Hom.right ((hcT s.pt).fac (mkCoc s) j)
      rw [hfac]
      exact (sFiberEquiv _ x₀ s.pt (s.π.app (op j))).property.2
    exact (sFiberEquiv p x₀ s.pt).symm ⟨lR, lUnder.w, hInr⟩
  · dsimp only [fiberConeOfCocone]
    apply (sFiberEquiv (c.ι.app j.unop ≫ p) x₀ s.pt).injective
    apply Subtype.ext
    rw [sFiberEquiv_restrict (c.ι.app j.unop) rfl x₀, Equiv.apply_symm_apply]
    exact congrArg Under.Hom.right ((hcT s.pt).fac (mkCoc s) j.unop)
  · apply (sFiberEquiv p x₀ s.pt).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    let mUnder : (LeanFormalizations.Quasicategories.simplicialJoinUnderLeft s.pt).obj c.pt ⟶
        Under.mk (toPt s.pt ≫ x₀) :=
      Under.homMk (sFiberEquiv p x₀ s.pt m).val (sFiberEquiv p x₀ s.pt m).property.1
    change mUnder.right = ((hcT s.pt).desc (mkCoc s)).right
    congr 1
    apply (hcT s.pt).uniq (mkCoc s)
    intro j
    apply CommaMorphism.ext
    · rfl
    · have hmj := congrArg (fun g ↦ (sFiberEquiv (c.ι.app j ≫ p) x₀ s.pt g).val) (hm (op j))
      change sJoinBif.map (𝟙 s.pt ×ₘ c.ι.app j) ≫ (sFiberEquiv p x₀ s.pt m).val =
        (sFiberEquiv (c.ι.app j ≫ p) x₀ s.pt (s.π.app (op j))).val
      rw [← hmj, sFiberEquiv_restrict (c.ι.app j) rfl x₀]

/-- Overcategory fiber of an initial diagram shape is terminal. -/
private def isTerminal_simplicialOvercategoryFiber_of_isInitial {A U : SSet.{u}}
    (hA : IsInitial A) (p : A ⟶ U) (x₀ : (Δ[0] : SSet.{u}) ⟶ U) :
    IsTerminal (simplicialOvercategoryFiber p x₀) := by
  let c : Cocone (Functor.empty.{u} SSet.{u}) :=
    { pt := A
      ι := { app := fun j ↦ j.as.elim, naturality := fun j _ _ ↦ j.as.elim } }
  have hc : IsColimit c :=
    IsColimit.mk (fun s ↦ hA.to s.pt) (fun _ j ↦ j.as.elim) (fun _ _ _ ↦ hA.hom_ext _ _)
  let hlim := isLimit_fiberConeOfCocone c hc p x₀
  exact IsTerminal.ofUniqueHom
    (fun T ↦ hlim.lift
      { pt := T, π := { app := fun j ↦ j.unop.as.elim, naturality := fun j _ _ ↦ j.unop.as.elim } })
    (fun T m ↦ hlim.uniq
      { pt := T, π := { app := fun j ↦ j.unop.as.elim, naturality := fun j _ _ ↦ j.unop.as.elim } } m
      (fun j ↦ j.unop.as.elim))

/-- Elementary criterion for a pushout descent map in `SSet` to be a monomorphism: it suffices
that both legs are monomorphisms and their degreewise intersection lies in the glued image. -/
private theorem mono_pushout_desc_of_injective {A B D W : SSet.{u}}
    (a : A ⟶ B) (b : A ⟶ D) (f : B ⟶ W) (g : D ⟶ W) (w : a ≫ f = b ≫ g)
    [Mono f] [Mono g]
    (hInter : ∀ (d : SimplexCategoryᵒᵖ) (y : B.obj d) (z : D.obj d),
      f.app d y = g.app d z → ∃ x : A.obj d, a.app d x = y ∧ b.app d x = z) :
    Mono (pushout.desc f g w) := by
  have : ∀ d : SimplexCategoryᵒᵖ, Mono ((pushout.desc f g w).app d) := fun d ↦ by
    rw [mono_iff_injective]
    let eval := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
    have hPo : IsPushout (a.app d) (b.app d) ((pushout.inl a b).app d) ((pushout.inr a b).app d) :=
      (IsPushout.of_hasPushout a b).map eval
    let descD := (pushout.desc f g w).app d
    have hInl : (pushout.inl a b).app d ≫ descD = f.app d :=
      NatTrans.congr_app (pushout.inl_desc f g w) d
    have hInr : (pushout.inr a b).app d ≫ descD = g.app d :=
      NatTrans.congr_app (pushout.inr_desc f g w) d
    have hfInj : Function.Injective (f.app d) := (mono_iff_injective (f.app d)).1 inferInstance
    have hgInj : Function.Injective (g.app d) := (mono_iff_injective (g.app d)).1 inferInstance
    have hfApp (y : B.obj d) : descD ((pushout.inl a b).app d y) = f.app d y :=
      ConcreteCategory.congr_hom hInl y
    have hgApp (z : D.obj d) : descD ((pushout.inr a b).app d z) = g.app d z :=
      ConcreteCategory.congr_hom hInr z
    intro p₁ p₂ hp
    obtain (⟨y₁, rfl⟩ | ⟨z₁, rfl⟩) := Types.eq_or_eq_of_isPushout hPo p₁ <;>
      obtain (⟨y₂, rfl⟩ | ⟨z₂, rfl⟩) := Types.eq_or_eq_of_isPushout hPo p₂
    · rw [hfApp, hfApp] at hp
      exact congrArg ((pushout.inl a b).app d) (hfInj hp)
    · rw [hfApp, hgApp] at hp
      obtain ⟨x, hx, hy⟩ := hInter d y₁ z₂ hp
      rw [← hx, ← hy]
      exact ConcreteCategory.congr_hom hPo.w x
    · rw [hgApp, hfApp] at hp
      obtain ⟨x, hx, hy⟩ := hInter d y₂ z₁ hp.symm
      rw [← hy, ← hx]
      exact (ConcreteCategory.congr_hom hPo.w x).symm
    · rw [hgApp, hgApp] at hp
      exact congrArg ((pushout.inr a b).app d) (hgInj hp)
  exact NatTrans.mono_of_mono_app _

/-- The corner object `Q(i) = (Δ¹ ⊗ A) ∪_A B` for `i : A ⟶ B` glued along `{1} ⊗ A`. -/
private abbrev cornerCyl {A B : SSet.{u}} (i : A ⟶ B) : SSet.{u} :=
  pushout (leftCylinderEndpoint 1 A) i

/-- The canonical comparison map `Q(i) ⟶ Δ¹ ⊗ B`. -/
private abbrev cornerCylMap {A B : SSet.{u}} (i : A ⟶ B) :
    cornerCyl i ⟶ (Δ[1] : SSet.{u}) ⊗ B :=
  pushout.desc ((Δ[1] : SSet.{u}) ◁ i) (leftCylinderEndpoint 1 B)
    (leftCylinderEndpoint_naturality 1 i).symm

@[reassoc (attr := simp)]
private theorem cornerCylMap_inl {A B : SSet.{u}} (i : A ⟶ B) :
    pushout.inl (leftCylinderEndpoint 1 A) i ≫ cornerCylMap i = (Δ[1] : SSet.{u}) ◁ i :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
private theorem cornerCylMap_inr {A B : SSet.{u}} (i : A ⟶ B) :
    pushout.inr (leftCylinderEndpoint 1 A) i ≫ cornerCylMap i = leftCylinderEndpoint 1 B :=
  pushout.inr_desc _ _ _

private theorem mono_cornerCylMap {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    Mono (cornerCylMap i) := by
  have : Mono ((Δ[1] : SSet.{u}) ◁ i) := by
    have : ∀ d, Mono (((Δ[1] : SSet.{u}) ◁ i).app d) := fun d ↦ by
      rw [mono_iff_injective]
      intro a b hab
      change (a.1, i.app d a.2) = (b.1, i.app d b.2) at hab
      exact Prod.ext (Prod.mk.inj hab).1
        ((mono_iff_injective (i.app d)).1 inferInstance (Prod.mk.inj hab).2)
    exact NatTrans.mono_of_mono_app _
  have : Mono (leftCylinderEndpoint 1 B) := mono_leftCylinderEndpoint 1 B
  apply mono_pushout_desc_of_injective
  intro d y z hyz
  change (y.1, i.app d y.2) = ((stdSimplex.δ (0 : Fin 2)).app d (stdSimplex.const 0 0 d), z) at hyz
  refine ⟨y.2, ?_, (Prod.mk.inj hyz).2⟩
  exact Prod.ext (Prod.mk.inj hyz).1.symm rfl

/-- If `i : A ⟶ B` is a monomorphism and the interval fiber restrictions over `A` and `B` are
trivial Kan fibrations, then the corner fiber restriction `Fib(Δ¹ ⊗ B) ⟶ Fib(Q(i))` is a
trivial Kan fibration. -/
private theorem trivialKanFibrations_corner_of_mono {A B U : SSet.{u}} [U.Quasicategory]
    (x₀ : (Δ[0] : SSet.{u}) ⟶ U) (i : A ⟶ B) [Mono i] (H : (Δ[1] : SSet.{u}) ⊗ B ⟶ U)
    (hA : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := ((Δ[1] : SSet.{u}) ◁ i) ≫ H)
        (r := leftCylinderEndpoint 1 A ≫ ((Δ[1] : SSet.{u}) ◁ i) ≫ H)
        (leftCylinderEndpoint 1 A) rfl x₀))
    (hB : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := H) (r := leftCylinderEndpoint 1 B ≫ H)
        (leftCylinderEndpoint 1 B) rfl x₀)) :
    trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := H) (r := cornerCylMap i ≫ H)
        (cornerCylMap i) rfl x₀) := by
  let θ := simplicialOvercategoryFiberRestrict (p := H) (r := cornerCylMap i ≫ H)
    (cornerCylMap i) rfl x₀
  let π₂ := simplicialOvercategoryFiberRestrict (p := cornerCylMap i ≫ H)
    (r := leftCylinderEndpoint 1 B ≫ H)
    (pushout.inr (leftCylinderEndpoint 1 A) i) (by rw [cornerCylMap_inr_assoc]) x₀
  have hPo := IsPushout.of_hasPushout (leftCylinderEndpoint 1 A) i
  have hPb := isPullback_simplicialOvercategoryFiberRestrict_of_isPushout hPo
    (p := cornerCylMap i ≫ H)
    (pB := ((Δ[1] : SSet.{u}) ◁ i) ≫ H)
    (pD := leftCylinderEndpoint 1 B ≫ H)
    (pA := leftCylinderEndpoint 1 A ≫ ((Δ[1] : SSet.{u}) ◁ i) ≫ H)
    (by rw [cornerCylMap_inl_assoc])
    (by rw [cornerCylMap_inr_assoc])
    rfl
    (by rw [← Category.assoc, ← leftCylinderEndpoint_naturality, Category.assoc]) x₀
  have hπ₂_triv : trivialKanFibrations π₂ := trivialKanFibrations.of_isPullback hPb hA
  have hComp : θ ≫ π₂ =
      simplicialOvercategoryFiberRestrict (p := H) (r := leftCylinderEndpoint 1 B ≫ H)
        (leftCylinderEndpoint 1 B) rfl x₀ := by
    rw [fiberRestrict_comp (pushout.inr (leftCylinderEndpoint 1 A) i) (cornerCylMap i) rfl
      (by rw [cornerCylMap_inr_assoc]) (by rw [cornerCylMap_inr]) x₀]
    exact fiberRestrict_congr (cornerCylMap_inr i) _ _ x₀
  have : (simplicialOvercategoryFiber H x₀).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ x₀
  have : (simplicialOvercategoryFiber (cornerCylMap i ≫ H) x₀).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ x₀
  have : (simplicialOvercategoryFiber (leftCylinderEndpoint 1 B ≫ H) x₀).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ x₀
  have hIsoπ₂ : IsIso (toKanHomotopyCategory.map π₂) :=
    isIso_toKanHomotopyCategory_of_trivialKan π₂ hπ₂_triv
  have hIsoComp : IsIso (toKanHomotopyCategory.map θ ≫ toKanHomotopyCategory.map π₂) := by
    rw [← CategoryTheory.Functor.map_comp, hComp]
    exact isIso_toKanHomotopyCategory_of_trivialKan _ hB
  have hIsoθ : IsIso (toKanHomotopyCategory.map θ) :=
    IsIso.of_isIso_comp_right (toKanHomotopyCategory.map θ) (toKanHomotopyCategory.map π₂)
  have hMono : Mono (cornerCylMap i) := mono_cornerCylMap i
  have hRF : IsRightFibration θ :=
    isRightFibration_simplicialOvercategoryFiberRestrict (cornerCylMap i) rfl x₀
  have hFib : Fibration θ :=
    fibration_of_rightFibrations_of_kanComplex θ ((isRightFibration_iff_rightFibrations θ).1 hRF)
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact rlp_monomorphisms_of_fibration_of_isIso_toKanHomotopyCategory_map θ hIsoθ

/-- Given a pushout square `A → B, A → D ⇒ P`, the corner map `Q(D → P) → Δ¹ ⊗ P` is a pushout
of the corner map `Q(A → B) → Δ¹ ⊗ B`. -/
private theorem isPushout_cornerCylMap_of_isPushout {A B D P : SSet.{u}}
    {i : A ⟶ B} {k : A ⟶ D} {a : B ⟶ P} {b : D ⟶ P} (h : IsPushout i k a b) :
    IsPushout (cornerCylMap i)
      (pushout.desc (((Δ[1] : SSet.{u}) ◁ k) ≫ pushout.inl (leftCylinderEndpoint 1 D) b)
        (a ≫ pushout.inr (leftCylinderEndpoint 1 D) b)
        (by
          rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc,
            pushout.condition, ← Category.assoc, ← h.w, Category.assoc]))
      ((Δ[1] : SSet.{u}) ◁ a)
      (cornerCylMap b) := by
  have hCylPo : IsPushout ((Δ[1] : SSet.{u}) ◁ i) ((Δ[1] : SSet.{u}) ◁ k)
      ((Δ[1] : SSet.{u}) ◁ a) ((Δ[1] : SSet.{u}) ◁ b) :=
    h.map (MonoidalCategory.tensorLeft (Δ[1] : SSet.{u}))
  have htop_w : leftCylinderEndpoint 1 A ≫ ((Δ[1] : SSet.{u}) ◁ k) ≫
      pushout.inl (leftCylinderEndpoint 1 D) b =
      i ≫ a ≫ pushout.inr (leftCylinderEndpoint 1 D) b := by
    rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc,
      pushout.condition, ← Category.assoc, ← h.w, Category.assoc]
  have hw : cornerCylMap i ≫ ((Δ[1] : SSet.{u}) ◁ a) =
      pushout.desc (((Δ[1] : SSet.{u}) ◁ k) ≫ pushout.inl (leftCylinderEndpoint 1 D) b)
        (a ≫ pushout.inr (leftCylinderEndpoint 1 D) b) htop_w ≫ cornerCylMap b := by
    apply pushout.hom_ext
    · rw [cornerCylMap_inl_assoc, pushout.inl_desc_assoc, Category.assoc, cornerCylMap_inl,
        ← whiskerLeft_comp, ← whiskerLeft_comp, h.w]
    · rw [cornerCylMap_inr_assoc, pushout.inr_desc_assoc, Category.assoc, cornerCylMap_inr,
        leftCylinderEndpoint_naturality]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
    (fun s ↦ hCylPo.desc s.inl (pushout.inl (leftCylinderEndpoint 1 D) b ≫ s.inr) (by
      have h1 := congrArg (pushout.inl (leftCylinderEndpoint 1 A) i ≫ ·) s.condition
      simpa only [Category.assoc, cornerCylMap_inl_assoc, pushout.inl_desc_assoc] using h1))
    (fun s ↦ hCylPo.inl_desc _ _ _)
    (fun s ↦ by
      apply pushout.hom_ext
      · rw [cornerCylMap_inl_assoc, hCylPo.inr_desc]
      · rw [cornerCylMap_inr_assoc]
        apply h.hom_ext
        · have h2 := congrArg (pushout.inr (leftCylinderEndpoint 1 A) i ≫ ·) s.condition
          rw [← Category.assoc, cornerCylMap_inr, ← Category.assoc, pushout.inr_desc,
            Category.assoc] at h2
          rw [← Category.assoc, ← leftCylinderEndpoint_naturality, Category.assoc, hCylPo.inl_desc]
          exact h2
        · rw [← Category.assoc, ← leftCylinderEndpoint_naturality, Category.assoc, hCylPo.inr_desc,
            ← Category.assoc, pushout.condition, Category.assoc])
    (fun s m hm1 hm2 ↦ by
      apply hCylPo.hom_ext
      · rw [hm1, hCylPo.inl_desc]
      · rw [hCylPo.inr_desc, ← hm2, ← Category.assoc, cornerCylMap_inl]))

/-- Pushout stability of trivial corner fiber restrictions. -/
private theorem trivialKanFibrations_corner_of_isPushout {A B D P U : SSet.{u}}
    {i : A ⟶ B} {k : A ⟶ D} {a : B ⟶ P} {b : D ⟶ P} (h : IsPushout i k a b)
    (H : (Δ[1] : SSet.{u}) ⊗ P ⟶ U) (x₀ : (Δ[0] : SSet.{u}) ⟶ U)
    (hi : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict
        (p := ((Δ[1] : SSet.{u}) ◁ a) ≫ H)
        (r := cornerCylMap i ≫ ((Δ[1] : SSet.{u}) ◁ a) ≫ H)
        (cornerCylMap i) rfl x₀)) :
    trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := H) (r := cornerCylMap b ≫ H)
        (cornerCylMap b) rfl x₀) := by
  have hPoCorner := isPushout_cornerCylMap_of_isPushout h
  have hPbCorner := isPullback_simplicialOvercategoryFiberRestrict_of_isPushout hPoCorner
    (p := H)
    (pB := ((Δ[1] : SSet.{u}) ◁ a) ≫ H)
    (pD := cornerCylMap b ≫ H)
    (pA := cornerCylMap i ≫ ((Δ[1] : SSet.{u}) ◁ a) ≫ H)
    rfl rfl rfl
    (by rw [← Category.assoc, ← hPoCorner.w, Category.assoc]) x₀
  exact trivialKanFibrations.of_isPullback hPbCorner hi

/-- Coproducts preserve triviality of corner fiber restrictions. -/
private theorem trivialKanFibrations_corner_coproduct {ι : Type u}
    (A B : ι → SSet.{u}) (i : ∀ c, A c ⟶ B c) {U : SSet.{u}} [U.Quasicategory]
    (x₀ : (Δ[0] : SSet.{u}) ⟶ U) (H : (Δ[1] : SSet.{u}) ⊗ (∐ B) ⟶ U)
    (hc : ∀ c, trivialKanFibrations
      (simplicialOvercategoryFiberRestrict
        (p := ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) ≫ H)
        (r := cornerCylMap (i c) ≫ ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) ≫ H)
        (cornerCylMap (i c)) rfl x₀)) :
    trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := H)
        (r := cornerCylMap (Limits.Sigma.map i) ≫ H)
        (cornerCylMap (Limits.Sigma.map i)) rfl x₀) := by
  let cB : Cocone (Discrete.functor B) :=
    { pt := ∐ B
      ι := Discrete.natTrans fun c ↦ Sigma.ι B c.as }
  have hcB : IsColimit cB := colimit.isColimit (Discrete.functor B)
  let cCylB : Cocone (Discrete.functor B ⋙ MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})) :=
    { pt := (Δ[1] : SSet.{u}) ⊗ (∐ B)
      ι := Discrete.natTrans fun c ↦ (Δ[1] : SSet.{u}) ◁ Sigma.ι B c.as }
  have hcCylB : IsColimit cCylB :=
    isColimitOfPreserves (MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})) hcB
  have hSigmaMap (c : ι) : Sigma.ι A c ≫ Limits.Sigma.map i = i c ≫ Sigma.ι B c := by simp
  let legQ (c : ι) : cornerCyl (i c) ⟶ cornerCyl (Limits.Sigma.map i) :=
    pushout.desc (((Δ[1] : SSet.{u}) ◁ Sigma.ι A c) ≫ pushout.inl _ _)
      (Sigma.ι B c ≫ pushout.inr _ _)
      (by
        rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc, pushout.condition,
          ← Category.assoc, hSigmaMap c, Category.assoc])
  let cQ : Cocone (Discrete.functor fun c ↦ cornerCyl (i c)) :=
    { pt := cornerCyl (Limits.Sigma.map i)
      ι := Discrete.natTrans fun c ↦ legQ c.as }
  have hcQ : IsColimit cQ := by
    let cA : Cocone (Discrete.functor A) :=
      { pt := ∐ A
        ι := Discrete.natTrans fun c ↦ Sigma.ι A c.as }
    have hcA : IsColimit cA := colimit.isColimit (Discrete.functor A)
    let cCylA : Cocone (Discrete.functor A ⋙ MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})) :=
      { pt := (Δ[1] : SSet.{u}) ⊗ (∐ A)
        ι := Discrete.natTrans fun c ↦ (Δ[1] : SSet.{u}) ◁ Sigma.ι A c.as }
    have hcCylA : IsColimit cCylA :=
      isColimitOfPreserves (MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})) hcA
    refine IsColimit.mk (fun s ↦ ?_) (fun s c ↦ ?_) (fun s m hm ↦ ?_)
    · refine pushout.desc
        (hcCylA.desc { pt := s.pt, ι := Discrete.natTrans fun c ↦ pushout.inl _ _ ≫ s.ι.app c })
        (hcB.desc { pt := s.pt, ι := Discrete.natTrans fun c ↦ pushout.inr _ _ ≫ s.ι.app c }) ?_
      apply hcA.hom_ext; intro c
      change (Sigma.ι A c.as ≫ leftCylinderEndpoint 1 (∐ A)) ≫ _ =
        (Sigma.ι A c.as ≫ Limits.Sigma.map i) ≫ _
      rw [← leftCylinderEndpoint_naturality, Category.assoc]
      have hfac1 : ((Δ[1] : SSet.{u}) ◁ Sigma.ι A c.as) ≫
          hcCylA.desc { pt := s.pt, ι := Discrete.natTrans fun c ↦ pushout.inl _ _ ≫ s.ι.app c } =
          pushout.inl _ _ ≫ s.ι.app c := hcCylA.fac _ c
      have hfac2 : Sigma.ι B c.as ≫
          hcB.desc { pt := s.pt, ι := Discrete.natTrans fun c ↦ pushout.inr _ _ ≫ s.ι.app c } =
          pushout.inr _ _ ≫ s.ι.app c := hcB.fac _ c
      rw [hfac1, hSigmaMap c.as, Category.assoc, hfac2, ← Category.assoc, ← Category.assoc,
        pushout.condition]
    · apply pushout.hom_ext
      · rw [← Category.assoc]
        change (pushout.inl (leftCylinderEndpoint 1 (A c.as)) (i c.as) ≫ legQ c.as) ≫ _ = _
        rw [pushout.inl_desc, Category.assoc, pushout.inl_desc]
        exact hcCylA.fac _ c
      · rw [← Category.assoc]
        change (pushout.inr (leftCylinderEndpoint 1 (A c.as)) (i c.as) ≫ legQ c.as) ≫ _ = _
        rw [pushout.inr_desc, Category.assoc, pushout.inr_desc]
        exact hcB.fac _ c
    · apply pushout.hom_ext
      · apply hcCylA.hom_ext; intro c
        rw [pushout.inl_desc, hcCylA.fac]
        have h := congrArg (pushout.inl (leftCylinderEndpoint 1 (A c.as)) (i c.as) ≫ ·) (hm c)
        dsimp only [cQ, legQ, Discrete.natTrans_app] at h
        rw [← Category.assoc, pushout.inl_desc, Category.assoc] at h
        exact h
      · apply hcB.hom_ext; intro c
        rw [pushout.inr_desc, hcB.fac]
        have h := congrArg (pushout.inr (leftCylinderEndpoint 1 (A c.as)) (i c.as) ≫ ·) (hm c)
        dsimp only [cQ, legQ, Discrete.natTrans_app] at h
        rw [← Category.assoc, pushout.inr_desc, Category.assoc] at h
        exact h
  have hLegCompat (c : ι) : legQ c ≫ cornerCylMap (Limits.Sigma.map i) =
      cornerCylMap (i c) ≫ ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, Category.assoc, cornerCylMap_inl, cornerCylMap_inl_assoc,
        ← whiskerLeft_comp, ← whiskerLeft_comp, hSigmaMap c]
    · rw [pushout.inr_desc_assoc, Category.assoc, cornerCylMap_inr, cornerCylMap_inr_assoc,
        leftCylinderEndpoint_naturality]
  have hLegH (c : ι) : legQ c ≫ cornerCylMap (Limits.Sigma.map i) ≫ H =
      cornerCylMap (i c) ≫ ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) ≫ H := by
    rw [← Category.assoc, hLegCompat c, Category.assoc]
  let hLimCyl := isLimit_fiberConeOfCocone cCylB hcCylB H x₀
  let hLimQ := isLimit_fiberConeOfCocone cQ hcQ (cornerCylMap (Limits.Sigma.map i) ≫ H) x₀
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro X Y k hk
  constructor
  intro u v sq
  have hLiftC : ∀ c : ι,
      ∃ l : Y ⟶ simplicialOvercategoryFiber (((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) ≫ H) x₀,
        k ≫ l = u ≫ simplicialOvercategoryFiberRestrict ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) rfl x₀ ∧
        l ≫ simplicialOvercategoryFiberRestrict (cornerCylMap (i c)) rfl x₀ =
          v ≫ simplicialOvercategoryFiberRestrict (legQ c) rfl x₀ ≫
            simplicialOvercategoryFiberRestrict
              (p := legQ c ≫ cornerCylMap (Limits.Sigma.map i) ≫ H)
              (r := cornerCylMap (i c) ≫ ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) ≫ H)
              (𝟙 (cornerCyl (i c)))
              (by rw [Category.id_comp, hLegH c]) x₀ := by
    intro c
    have hsqC : CommSq (u ≫ simplicialOvercategoryFiberRestrict ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) rfl x₀) k
        (simplicialOvercategoryFiberRestrict (p := ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) ≫ H)
          (r := cornerCylMap (i c) ≫ ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) ≫ H)
          (cornerCylMap (i c)) rfl x₀)
        (v ≫ simplicialOvercategoryFiberRestrict (legQ c) rfl x₀ ≫
          simplicialOvercategoryFiberRestrict
            (p := legQ c ≫ cornerCylMap (Limits.Sigma.map i) ≫ H)
            (r := cornerCylMap (i c) ≫ ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) ≫ H)
            (𝟙 (cornerCyl (i c)))
            (by rw [Category.id_comp, hLegH c]) x₀) := ⟨by
      rw [Category.assoc, ← Category.assoc k v, ← sq.w, Category.assoc]
      congr 1
      rw [fiberRestrict_comp (cornerCylMap (i c)) ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) rfl rfl rfl x₀,
        fiberRestrict_comp (𝟙 _) (legQ c) rfl (by rw [Category.id_comp, hLegH c])
          (by rw [Category.id_comp, hLegH c]) x₀,
        fiberRestrict_comp (𝟙 _ ≫ legQ c) (cornerCylMap (Limits.Sigma.map i)) rfl
          (by rw [Category.id_comp, hLegH c])
          (by rw [Category.id_comp, Category.assoc, hLegH c]) x₀]
      exact fiberRestrict_congr (by rw [Category.id_comp, hLegCompat c]) _ _ x₀⟩
    have hcc := hc c
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hcc
    have hLift := hcc k hk
    obtain ⟨⟨l⟩⟩ := hLift.sq_hasLift hsqC
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  choose lC hlC_left hlC_right using hLiftC
  let coneL : Cone (fiberDiagramOfCocone cCylB H x₀) :=
    { pt := Y
      π :=
        { app := fun j ↦ lC j.unop.as
          naturality := fun j k f ↦ by
            have hjk : j = k := by
              cases j with | op j' => cases k with | op k' =>
              congr 1; exact Discrete.ext (Discrete.eq_of_hom f.unop).symm
            subst hjk
            have hf : f = 𝟙 j := Subsingleton.elim _ _
            subst hf
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
            change 𝟙 Y ≫ lC j.unop.as = lC j.unop.as ≫ (fiberDiagramOfCocone cCylB H x₀).map (𝟙 j)
            rw [CategoryTheory.Functor.map_id, Category.id_comp]
            exact (Category.comp_id _).symm } }
  let l : Y ⟶ simplicialOvercategoryFiber H x₀ := hLimCyl.lift coneL
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply hLimCyl.hom_ext
    intro j
    rw [Category.assoc, hLimCyl.fac]
    exact hlC_left j.unop.as
  · apply hLimQ.hom_ext
    intro j
    let c := j.unop.as
    let isoMap := simplicialOvercategoryFiberRestrict
      (p := legQ c ≫ cornerCylMap (Limits.Sigma.map i) ≫ H)
      (r := cornerCylMap (i c) ≫ ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) ≫ H)
      (𝟙 (cornerCyl (i c))) (by rw [Category.id_comp, hLegH c]) x₀
    let isoInv := simplicialOvercategoryFiberRestrict
      (p := cornerCylMap (i c) ≫ ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) ≫ H)
      (r := legQ c ≫ cornerCylMap (Limits.Sigma.map i) ≫ H)
      (𝟙 (cornerCyl (i c))) (by rw [Category.id_comp, ← hLegH c]) x₀
    have hIsoEq : IsIso isoMap := ⟨⟨isoInv, by
        rw [fiberRestrict_comp (𝟙 _) (𝟙 _) _ _ (by rw [Category.id_comp, Category.id_comp]) x₀]
        exact (fiberRestrict_congr (Category.id_comp _) _ (Category.id_comp _) x₀).trans
          (fiberRestrict_id _ x₀),
      by
        rw [fiberRestrict_comp (𝟙 _) (𝟙 _) _ _ (by rw [Category.id_comp, Category.id_comp]) x₀]
        exact (fiberRestrict_congr (Category.id_comp _) _ (Category.id_comp _) x₀).trans
          (fiberRestrict_id _ x₀)⟩⟩
    apply (cancel_mono isoMap).1
    have hComm : simplicialOvercategoryFiberRestrict (cornerCylMap (Limits.Sigma.map i)) rfl x₀ ≫
        simplicialOvercategoryFiberRestrict (legQ c) rfl x₀ ≫ isoMap =
        simplicialOvercategoryFiberRestrict ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) rfl x₀ ≫
        simplicialOvercategoryFiberRestrict (cornerCylMap (i c)) rfl x₀ := by
      dsimp only [isoMap]
      rw [fiberRestrict_comp (cornerCylMap (i c)) ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) rfl rfl rfl x₀,
        fiberRestrict_comp (𝟙 _) (legQ c) rfl (by rw [Category.id_comp, hLegH c])
          (by rw [Category.id_comp, hLegH c]) x₀,
        fiberRestrict_comp (𝟙 _ ≫ legQ c) (cornerCylMap (Limits.Sigma.map i)) rfl
          (by rw [Category.id_comp, hLegH c])
          (by rw [Category.id_comp, Category.assoc, hLegH c]) x₀]
      exact fiberRestrict_congr (by rw [Category.id_comp, hLegCompat c]) _ _ x₀
    change (l ≫ simplicialOvercategoryFiberRestrict (cornerCylMap (Limits.Sigma.map i)) rfl x₀) ≫
        simplicialOvercategoryFiberRestrict (legQ c) rfl x₀ ≫ isoMap =
      (v ≫ simplicialOvercategoryFiberRestrict (legQ c) rfl x₀) ≫ isoMap
    rw [Category.assoc l, hComm, ← Category.assoc l]
    have hfac : l ≫ simplicialOvercategoryFiberRestrict ((Δ[1] : SSet.{u}) ◁ Sigma.ι B c) rfl x₀ =
        lC c := hLimCyl.fac coneL j
    rw [hfac, Category.assoc]
    exact hlC_right c

open SSet.relativeCellComplexOfMono

private abbrev emptyInc (X : SSet.{u}) : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ X :=
  (⊥ : X.Subcomplex).ι

private abbrev skOf (X : SSet.{u}) (n : ℕ) := SSet.skeletonOfMono (emptyInc X) n

private theorem skOf_eq_top_of_dim {X : SSet.{u}} (n : ℕ) [X.HasDimensionLT n] :
    skOf X n = ⊤ := by
  apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
  intro d hd a _
  rw [SSet.skeletonOfMono_obj_eq_top (emptyInc X) hd]
  exact Set.mem_univ _

private theorem trivialKanFibrations_fiberIntervalRestrict_of_iso {A B U : SSet.{u}}
    (e : A ≅ B) (H : (Δ[1] : SSet.{u}) ⊗ B ⟶ U) (x₀ : (Δ[0] : SSet.{u}) ⟶ U)
    (hA : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict
        (p := ((Δ[1] : SSet.{u}) ◁ e.hom) ≫ H)
        (r := leftCylinderEndpoint 1 A ≫ ((Δ[1] : SSet.{u}) ◁ e.hom) ≫ H)
        (leftCylinderEndpoint 1 A) rfl x₀)) :
    trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := H) (r := leftCylinderEndpoint 1 B ≫ H)
        (leftCylinderEndpoint 1 B) rfl x₀) := by
  let fTop := simplicialOvercategoryFiberRestrict (p := H) (r := ((Δ[1] : SSet.{u}) ◁ e.hom) ≫ H)
    ((Δ[1] : SSet.{u}) ◁ e.hom) rfl x₀
  let fTopInv := simplicialOvercategoryFiberRestrict (p := ((Δ[1] : SSet.{u}) ◁ e.hom) ≫ H) (r := H)
    ((Δ[1] : SSet.{u}) ◁ e.inv)
    (by rw [← Category.assoc, ← whiskerLeft_comp, e.inv_hom_id, whiskerLeft_id, Category.id_comp]) x₀
  let fBot := simplicialOvercategoryFiberRestrict (p := leftCylinderEndpoint 1 B ≫ H)
    (r := leftCylinderEndpoint 1 A ≫ ((Δ[1] : SSet.{u}) ◁ e.hom) ≫ H)
    e.hom (by rw [← Category.assoc, ← leftCylinderEndpoint_naturality, Category.assoc]) x₀
  let fBotInv := simplicialOvercategoryFiberRestrict
    (p := leftCylinderEndpoint 1 A ≫ ((Δ[1] : SSet.{u}) ◁ e.hom) ≫ H)
    (r := leftCylinderEndpoint 1 B ≫ H)
    e.inv (by
      rw [← Category.assoc, ← leftCylinderEndpoint_naturality 1 e.inv,
        Category.assoc (leftCylinderEndpoint 1 B), ← Category.assoc ((Δ[1] : SSet.{u}) ◁ e.inv),
        ← whiskerLeft_comp, e.inv_hom_id, whiskerLeft_id, Category.id_comp]) x₀
  have hIsoTop : IsIso fTop := ⟨⟨fTopInv, by
      rw [fiberRestrict_comp _ _ rfl _
        (by rw [← whiskerLeft_comp, e.inv_hom_id, whiskerLeft_id, Category.id_comp]) x₀]
      exact (fiberRestrict_congr (by rw [← whiskerLeft_comp, e.inv_hom_id, whiskerLeft_id]) _
        (Category.id_comp H) x₀).trans (fiberRestrict_id H x₀),
    by
      rw [fiberRestrict_comp _ _ _ rfl
        (by rw [← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id, Category.id_comp]) x₀]
      exact (fiberRestrict_congr (by rw [← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id]) _
        (Category.id_comp _) x₀).trans (fiberRestrict_id _ x₀)⟩⟩
  have hIsoBot : IsIso fBot := ⟨⟨fBotInv, by
      rw [fiberRestrict_comp _ _ _ _ (by rw [e.inv_hom_id, Category.id_comp]) x₀]
      exact (fiberRestrict_congr e.inv_hom_id _ (Category.id_comp _) x₀).trans (fiberRestrict_id _ x₀),
    by
      rw [fiberRestrict_comp _ _ _ _ (by rw [e.hom_inv_id, Category.id_comp]) x₀]
      exact (fiberRestrict_congr e.hom_inv_id _ (Category.id_comp _) x₀).trans (fiberRestrict_id _ x₀)⟩⟩
  have hsq : simplicialOvercategoryFiberRestrict (p := H) (r := leftCylinderEndpoint 1 B ≫ H)
        (leftCylinderEndpoint 1 B) rfl x₀ ≫ fBot =
      fTop ≫ simplicialOvercategoryFiberRestrict
        (p := ((Δ[1] : SSet.{u}) ◁ e.hom) ≫ H)
        (r := leftCylinderEndpoint 1 A ≫ ((Δ[1] : SSet.{u}) ◁ e.hom) ≫ H)
        (leftCylinderEndpoint 1 A) rfl x₀ := by
    rw [fiberRestrict_comp _ _ rfl _ (by rw [← leftCylinderEndpoint_naturality, Category.assoc]) x₀,
      fiberRestrict_comp _ _ rfl rfl (by rw [Category.assoc]) x₀]
    exact fiberRestrict_congr (leftCylinderEndpoint_naturality 1 e.hom).symm _ _ x₀
  exact (trivialKanFibrations.arrow_mk_iso_iff (Arrow.isoMk (asIso fTop) (asIso fBot) hsq.symm)).2 hA

/-- Joint skeletal induction: for every `n : ℕ`, every simplicial set `X`, and every `H : Δ¹ ⊗ X ⟶ U`
whose vertex restrictions are trivial Kan fibrations, both the `n`-skeleton interval restriction and
the `(n → n + 1)` corner restriction are trivial Kan fibrations. -/
private theorem trivialKanFibrations_fiberIntervalRestrict_sk {U : SSet.{u}} [U.Quasicategory]
    (x₀ : (Δ[0] : SSet.{u}) ⟶ U) (n : ℕ) :
    ∀ (X : SSet.{u}) (H : (Δ[1] : SSet.{u}) ⊗ X ⟶ U)
      (_hpt : ∀ x : X _⦋0⦌, trivialKanFibrations
        (simplicialOvercategoryFiberRestrict
          (p := ((Δ[1] : SSet.{u}) ◁ SSet.const x) ≫ H)
          (r := SSet.const x ≫ leftCylinderEndpoint 1 X ≫ H)
          (leftCylinderEndpoint 1 (Δ[0] : SSet.{u}))
          (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀)),
      trivialKanFibrations
        (simplicialOvercategoryFiberRestrict
          (p := ((Δ[1] : SSet.{u}) ◁ (skOf X n).ι) ≫ H)
          (r := leftCylinderEndpoint 1 (skOf X n : SSet.{u}) ≫ ((Δ[1] : SSet.{u}) ◁ (skOf X n).ι) ≫ H)
          (leftCylinderEndpoint 1 (skOf X n : SSet.{u})) rfl x₀) ∧
      trivialKanFibrations
        (simplicialOvercategoryFiberRestrict
          (p := ((Δ[1] : SSet.{u}) ◁ (skOf X (n + 1)).ι) ≫ H)
          (r := cornerCylMap (r (emptyInc X) n) ≫ ((Δ[1] : SSet.{u}) ◁ (skOf X (n + 1)).ι) ≫ H)
          (cornerCylMap (r (emptyInc X) n)) rfl x₀) := by
  induction n with
  | zero =>
    intro X H hpt
    have h0 : trivialKanFibrations
        (simplicialOvercategoryFiberRestrict
          (p := ((Δ[1] : SSet.{u}) ◁ (skOf X 0).ι) ≫ H)
          (r := leftCylinderEndpoint 1 (skOf X 0 : SSet.{u}) ≫ ((Δ[1] : SSet.{u}) ◁ (skOf X 0).ι) ≫ H)
          (leftCylinderEndpoint 1 (skOf X 0 : SSet.{u})) rfl x₀) := by
      have hz : skOf X 0 = ⊥ :=
        (SSet.skeletonOfMono_zero (emptyInc X)).trans (Subfunctor.range_ι _)
      let I : IsInitial (skOf X 0 : SSet.{u}) :=
        (SSet.Subcomplex.isInitialBot (X := X)).ofIso (Subcomplex.eqToIso hz.symm)
      let ICyl : IsInitial ((Δ[1] : SSet.{u}) ⊗ (skOf X 0 : SSet.{u})) :=
        IsInitial.ofUniqueHom
          (fun Y ↦ (isColimitOfPreserves (MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})) I).desc
            { pt := Y, ι := { app := fun j ↦ j.as.elim, naturality := fun j _ _ ↦ j.as.elim } })
          (fun Y m ↦ (isColimitOfPreserves (MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})) I).uniq
            { pt := Y, ι := { app := fun j ↦ j.as.elim, naturality := fun j _ _ ↦ j.as.elim } } m
            (fun j ↦ j.as.elim))
      let T1 := isTerminal_simplicialOvercategoryFiber_of_isInitial ICyl
        (((Δ[1] : SSet.{u}) ◁ (skOf X 0).ι) ≫ H) x₀
      let T2 := isTerminal_simplicialOvercategoryFiber_of_isInitial I
        (leftCylinderEndpoint 1 (skOf X 0 : SSet.{u}) ≫ ((Δ[1] : SSet.{u}) ◁ (skOf X 0).ι) ≫ H) x₀
      have : IsIso (simplicialOvercategoryFiberRestrict
          (p := ((Δ[1] : SSet.{u}) ◁ (skOf X 0).ι) ≫ H)
          (r := leftCylinderEndpoint 1 (skOf X 0 : SSet.{u}) ≫ ((Δ[1] : SSet.{u}) ◁ (skOf X 0).ι) ≫ H)
          (leftCylinderEndpoint 1 (skOf X 0 : SSet.{u})) rfl x₀) :=
        ⟨⟨T1.from _, T1.hom_ext _ _, T2.hom_ext _ _⟩⟩
      exact MorphismProperty.of_isIso _ _
    refine ⟨h0, ?_⟩
    let i := emptyInc X
    let H1 : (Δ[1] : SSet.{u}) ⊗ (skOf X 1 : SSet.{u}) ⟶ U :=
      ((Δ[1] : SSet.{u}) ◁ (skOf X 1).ι) ≫ H
    have hCells : ∀ c : Cell i 0, trivialKanFibrations
        (simplicialOvercategoryFiberRestrict
          (p := ((Δ[1] : SSet.{u}) ◁ Sigma.ι (fun _ : Cell i 0 ↦ (Δ[0] : SSet.{u})) c) ≫
            (((Δ[1] : SSet.{u}) ◁ b i 0) ≫ H1))
          (r := cornerCylMap (SSet.boundary 0).ι ≫
            ((Δ[1] : SSet.{u}) ◁ Sigma.ι (fun _ : Cell i 0 ↦ (Δ[0] : SSet.{u})) c) ≫
            (((Δ[1] : SSet.{u}) ◁ b i 0) ≫ H1))
          (cornerCylMap (SSet.boundary 0).ι) rfl x₀) := by
      intro c
      let φc : (Δ[0] : SSet.{u}) ⟶ X :=
        Sigma.ι (fun _ : Cell i 0 ↦ (Δ[0] : SSet.{u})) c ≫ b i 0 ≫ (skOf X 1).ι
      have hH_eq : ((Δ[1] : SSet.{u}) ◁ Sigma.ι (fun _ : Cell i 0 ↦ (Δ[0] : SSet.{u})) c) ≫
          (((Δ[1] : SSet.{u}) ◁ b i 0) ≫ H1) = ((Δ[1] : SSet.{u}) ◁ φc) ≫ H := by
        dsimp only [H1, φc]; simp only [← Category.assoc, ← whiskerLeft_comp]
      apply trivialKanFibrations_corner_of_mono
      · have hBd0 : (SSet.boundary 0 : (Δ[0] : SSet.{u}).Subcomplex) = ⊥ := by
          ext ⟨⟨m⟩⟩ s
          change s ∈ (SSet.boundary 0).obj (op ⦋m⦌) ↔ False
          simp only [iff_false]
          intro hs
          obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s).1 hs
          exact hj ⟨0, Fin.ext (by omega)⟩
        let I0 : IsInitial (∂Δ[0] : SSet.{u}) :=
          (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).ofIso (Subcomplex.eqToIso hBd0.symm)
        let ICyl0 : IsInitial ((Δ[1] : SSet.{u}) ⊗ (∂Δ[0] : SSet.{u})) :=
          IsInitial.ofUniqueHom
            (fun Y ↦ (isColimitOfPreserves (MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})) I0).desc
              { pt := Y, ι := { app := fun j ↦ j.as.elim, naturality := fun j _ _ ↦ j.as.elim } })
            (fun Y m ↦ (isColimitOfPreserves (MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})) I0).uniq
              { pt := Y, ι := { app := fun j ↦ j.as.elim, naturality := fun j _ _ ↦ j.as.elim } } m
              (fun j ↦ j.as.elim))
        let T1 := isTerminal_simplicialOvercategoryFiber_of_isInitial ICyl0
          (((Δ[1] : SSet.{u}) ◁ (SSet.boundary 0).ι) ≫
            ((Δ[1] : SSet.{u}) ◁ Sigma.ι (fun _ : Cell i 0 ↦ (Δ[0] : SSet.{u})) c) ≫
            (((Δ[1] : SSet.{u}) ◁ b i 0) ≫ H1)) x₀
        let T2 := isTerminal_simplicialOvercategoryFiber_of_isInitial I0
          (leftCylinderEndpoint 1 (∂Δ[0] : SSet.{u}) ≫
            ((Δ[1] : SSet.{u}) ◁ (SSet.boundary 0).ι) ≫
            ((Δ[1] : SSet.{u}) ◁ Sigma.ι (fun _ : Cell i 0 ↦ (Δ[0] : SSet.{u})) c) ≫
            (((Δ[1] : SSet.{u}) ◁ b i 0) ≫ H1)) x₀
        have : IsIso (simplicialOvercategoryFiberRestrict
            (p := ((Δ[1] : SSet.{u}) ◁ (SSet.boundary 0).ι) ≫
              ((Δ[1] : SSet.{u}) ◁ Sigma.ι (fun _ : Cell i 0 ↦ (Δ[0] : SSet.{u})) c) ≫
              (((Δ[1] : SSet.{u}) ◁ b i 0) ≫ H1))
            (r := leftCylinderEndpoint 1 (∂Δ[0] : SSet.{u}) ≫
              ((Δ[1] : SSet.{u}) ◁ (SSet.boundary 0).ι) ≫
              ((Δ[1] : SSet.{u}) ◁ Sigma.ι (fun _ : Cell i 0 ↦ (Δ[0] : SSet.{u})) c) ≫
              (((Δ[1] : SSet.{u}) ◁ b i 0) ≫ H1))
            (leftCylinderEndpoint 1 (∂Δ[0] : SSet.{u})) rfl x₀) :=
          ⟨⟨T1.from _, T1.hom_ext _ _, T2.hom_ext _ _⟩⟩
        exact MorphismProperty.of_isIso _ _
      · let x' : X _⦋0⦌ := SSet.yonedaEquiv φc
        have hφ_const : SSet.const x' = φc := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        exact trivialKanFibrations_fiberRestrict_congr
          (by rw [hH_eq, hφ_const])
          (by rw [hH_eq, ← Category.assoc, ← leftCylinderEndpoint_naturality, Category.assoc, hφ_const])
          rfl _ rfl x₀ (hpt x')
    have hCop := trivialKanFibrations_corner_coproduct
      (fun _ : Cell i 0 ↦ (∂Δ[0] : SSet.{u}))
      (fun _ : Cell i 0 ↦ (Δ[0] : SSet.{u}))
      (fun _ ↦ (SSet.boundary 0).ι) x₀ (((Δ[1] : SSet.{u}) ◁ b i 0) ≫ H1) hCells
    exact trivialKanFibrations_corner_of_isPushout (SSet.relativeCellComplexOfMono.isPushout i 0).flip
      H1 x₀ hCop
  | succ n ih =>
    intro X H hpt
    obtain ⟨hSkN, hCornN⟩ := ih X H hpt
    let i := emptyInc X
    let Hn1 : (Δ[1] : SSet.{u}) ⊗ (skOf X (n + 1) : SSet.{u}) ⟶ U :=
      ((Δ[1] : SSet.{u}) ◁ (skOf X (n + 1)).ι) ≫ H
    have hRn : r i n ≫ (skOf X (n + 1)).ι = (skOf X n).ι := Subcomplex.homOfLE_ι _
    have hPoRn := IsPushout.of_hasPushout (leftCylinderEndpoint 1 (skOf X n : SSet.{u})) (r i n)
    have hPbRn := isPullback_simplicialOvercategoryFiberRestrict_of_isPushout hPoRn
      (p := cornerCylMap (r i n) ≫ Hn1)
      (pB := ((Δ[1] : SSet.{u}) ◁ (skOf X n).ι) ≫ H)
      (pD := leftCylinderEndpoint 1 (skOf X (n + 1) : SSet.{u}) ≫ Hn1)
      (pA := leftCylinderEndpoint 1 (skOf X n : SSet.{u}) ≫ ((Δ[1] : SSet.{u}) ◁ (skOf X n).ι) ≫ H)
      (by
        dsimp only [Hn1]
        rw [cornerCylMap_inl_assoc, ← Category.assoc, ← whiskerLeft_comp, hRn])
      (by rw [cornerCylMap_inr_assoc])
      rfl
      (by
        dsimp only [Hn1]
        rw [← Category.assoc, ← leftCylinderEndpoint_naturality, Category.assoc,
          ← Category.assoc ((Δ[1] : SSet.{u}) ◁ r i n), ← whiskerLeft_comp, hRn]) x₀
    have hπ₂ : trivialKanFibrations
        (simplicialOvercategoryFiberRestrict (p := cornerCylMap (r i n) ≫ Hn1)
          (r := leftCylinderEndpoint 1 (skOf X (n + 1) : SSet.{u}) ≫ Hn1)
          (pushout.inr (leftCylinderEndpoint 1 (skOf X n : SSet.{u})) (r i n))
          (by rw [cornerCylMap_inr_assoc]) x₀) :=
      trivialKanFibrations.of_isPullback hPbRn hSkN
    have hSkN1 : trivialKanFibrations
        (simplicialOvercategoryFiberRestrict (p := Hn1)
          (r := leftCylinderEndpoint 1 (skOf X (n + 1) : SSet.{u}) ≫ Hn1)
          (leftCylinderEndpoint 1 (skOf X (n + 1) : SSet.{u})) rfl x₀) := by
      have hComp := trivialKanFibrations.comp_mem _ _ hCornN hπ₂
      rw [fiberRestrict_comp (pushout.inr _ _) (cornerCylMap (r i n)) rfl
        (by rw [cornerCylMap_inr_assoc]) (by rw [cornerCylMap_inr]) x₀] at hComp
      exact trivialKanFibrations_fiberRestrict_congr rfl rfl (cornerCylMap_inr (r i n)) _ rfl x₀ hComp
    refine ⟨hSkN1, ?_⟩
    let Hn2 : (Δ[1] : SSet.{u}) ⊗ (skOf X (n + 2) : SSet.{u}) ⟶ U :=
      ((Δ[1] : SSet.{u}) ◁ (skOf X (n + 2)).ι) ≫ H
    have hCells : ∀ c : Cell i (n + 1), trivialKanFibrations
        (simplicialOvercategoryFiberRestrict
          (p := ((Δ[1] : SSet.{u}) ◁ Sigma.ι (fun _ : Cell i (n + 1) ↦ (Δ[n + 1] : SSet.{u})) c) ≫
            (((Δ[1] : SSet.{u}) ◁ b i (n + 1)) ≫ Hn2))
          (r := cornerCylMap (SSet.boundary (n + 1)).ι ≫
            ((Δ[1] : SSet.{u}) ◁ Sigma.ι (fun _ : Cell i (n + 1) ↦ (Δ[n + 1] : SSet.{u})) c) ≫
            (((Δ[1] : SSet.{u}) ◁ b i (n + 1)) ≫ Hn2))
          (cornerCylMap (SSet.boundary (n + 1)).ι) rfl x₀) := by
      intro c
      let φc : (Δ[n + 1] : SSet.{u}) ⟶ X :=
        Sigma.ι (fun _ : Cell i (n + 1) ↦ (Δ[n + 1] : SSet.{u})) c ≫ b i (n + 1) ≫ (skOf X (n + 2)).ι
      have hH_eq : ((Δ[1] : SSet.{u}) ◁ Sigma.ι (fun _ : Cell i (n + 1) ↦ (Δ[n + 1] : SSet.{u})) c) ≫
          (((Δ[1] : SSet.{u}) ◁ b i (n + 1)) ≫ Hn2) = ((Δ[1] : SSet.{u}) ◁ φc) ≫ H := by
        dsimp only [Hn2, φc]; simp only [← Category.assoc, ← whiskerLeft_comp]
      apply trivialKanFibrations_corner_of_mono
      · let B : SSet.{u} := ∂Δ[n + 1]
        let HB : (Δ[1] : SSet.{u}) ⊗ B ⟶ U :=
          ((Δ[1] : SSet.{u}) ◁ (SSet.boundary (n + 1)).ι) ≫
            ((Δ[1] : SSet.{u}) ◁ Sigma.ι (fun _ : Cell i (n + 1) ↦ (Δ[n + 1] : SSet.{u})) c) ≫
            (((Δ[1] : SSet.{u}) ◁ b i (n + 1)) ≫ Hn2)
        have hptB : ∀ x : B _⦋0⦌, trivialKanFibrations
            (simplicialOvercategoryFiberRestrict
              (p := ((Δ[1] : SSet.{u}) ◁ SSet.const x) ≫ HB)
              (r := SSet.const x ≫ leftCylinderEndpoint 1 B ≫ HB)
              (leftCylinderEndpoint 1 (Δ[0] : SSet.{u}))
              (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀) := by
          intro x
          let φB : B ⟶ X := (SSet.boundary (n + 1)).ι ≫ φc
          have hHB_eq : HB = ((Δ[1] : SSet.{u}) ◁ φB) ≫ H := by
            dsimp only [HB, φB]; rw [hH_eq, ← Category.assoc, ← whiskerLeft_comp]
          have hconst : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B) ≫ φB =
              SSet.const (φB.app (op ⦋0⦌) x) := SSet.const_comp _ _
          exact trivialKanFibrations_fiberRestrict_congr
            (by rw [hHB_eq, ← Category.assoc, ← whiskerLeft_comp, hconst])
            (by rw [hHB_eq, ← Category.assoc (leftCylinderEndpoint 1 B), leftCylinderEndpoint_naturality,
              Category.assoc, ← Category.assoc (SSet.const x), hconst])
            rfl _ _ x₀ (hpt (φB.app (op ⦋0⦌) x))
        obtain ⟨hSkB_0, hSkB_1⟩ := ih B HB hptB
        have hRnB : r (emptyInc B) n ≫ (skOf B (n + 1)).ι = (skOf B n).ι := Subcomplex.homOfLE_ι _
        have hPoB := IsPushout.of_hasPushout (leftCylinderEndpoint 1 (skOf B n : SSet.{u})) (r (emptyInc B) n)
        have hPbB := isPullback_simplicialOvercategoryFiberRestrict_of_isPushout hPoB
          (p := cornerCylMap (r (emptyInc B) n) ≫ ((Δ[1] : SSet.{u}) ◁ (skOf B (n + 1)).ι) ≫ HB)
          (pB := ((Δ[1] : SSet.{u}) ◁ (skOf B n).ι) ≫ HB)
          (pD := leftCylinderEndpoint 1 (skOf B (n + 1) : SSet.{u}) ≫ ((Δ[1] : SSet.{u}) ◁ (skOf B (n + 1)).ι) ≫ HB)
          (pA := leftCylinderEndpoint 1 (skOf B n : SSet.{u}) ≫ ((Δ[1] : SSet.{u}) ◁ (skOf B n).ι) ≫ HB)
          (by rw [cornerCylMap_inl_assoc, ← Category.assoc, ← whiskerLeft_comp, hRnB])
          (by rw [cornerCylMap_inr_assoc])
          rfl
          (by
            rw [← Category.assoc, ← leftCylinderEndpoint_naturality, Category.assoc,
              ← Category.assoc ((Δ[1] : SSet.{u}) ◁ r (emptyInc B) n), ← whiskerLeft_comp, hRnB]) x₀
        have hSkB_n1 : trivialKanFibrations
            (simplicialOvercategoryFiberRestrict
              (p := ((Δ[1] : SSet.{u}) ◁ (skOf B (n + 1)).ι) ≫ HB)
              (r := leftCylinderEndpoint 1 (skOf B (n + 1) : SSet.{u}) ≫ ((Δ[1] : SSet.{u}) ◁ (skOf B (n + 1)).ι) ≫ HB)
              (leftCylinderEndpoint 1 (skOf B (n + 1) : SSet.{u})) rfl x₀) := by
          have hComp := trivialKanFibrations.comp_mem _ _ hSkB_1
            (trivialKanFibrations.of_isPullback hPbB hSkB_0)
          rw [fiberRestrict_comp (pushout.inr _ _) (cornerCylMap (r (emptyInc B) n)) rfl
            (by rw [cornerCylMap_inr_assoc]) (by rw [cornerCylMap_inr]) x₀] at hComp
          exact trivialKanFibrations_fiberRestrict_congr rfl rfl (cornerCylMap_inr (r (emptyInc B) n)) _ rfl x₀ hComp
        have htop : skOf B (n + 1) = ⊤ := skOf_eq_top_of_dim (X := B) (n + 1)
        let eB : (skOf B (n + 1) : SSet.{u}) ≅ B := Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso B
        have heB : eB.hom = (skOf B (n + 1)).ι := Subcomplex.homOfLE_ι htop.le
        apply trivialKanFibrations_fiberIntervalRestrict_of_iso eB HB x₀
        rw [heB]
        exact hSkB_n1
      · apply trivialKanFibrations_fiberIntervalRestrict_simplex x₀ (n + 1)
        let v0 : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
        let x' : X _⦋0⦌ := SSet.yonedaEquiv (v0 ≫ φc)
        have hconst : SSet.const x' = v0 ≫ φc := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        exact trivialKanFibrations_fiberRestrict_congr
          (by rw [hH_eq, ← Category.assoc, ← whiskerLeft_comp, hconst])
          (by rw [hH_eq, ← Category.assoc (leftCylinderEndpoint 1 _), leftCylinderEndpoint_naturality,
            Category.assoc, ← Category.assoc v0, hconst])
          rfl _ _ x₀ (hpt x')
    have hCop := trivialKanFibrations_corner_coproduct
      (fun _ : Cell i (n + 1) ↦ (∂Δ[n + 1] : SSet.{u}))
      (fun _ : Cell i (n + 1) ↦ (Δ[n + 1] : SSet.{u}))
      (fun _ ↦ (SSet.boundary (n + 1)).ι) x₀ (((Δ[1] : SSet.{u}) ◁ b i (n + 1)) ≫ Hn2) hCells
    exact trivialKanFibrations_corner_of_isPushout (SSet.relativeCellComplexOfMono.isPushout i (n + 1)).flip
      Hn2 x₀ hCop

/-- **Skeletal fiber interval criterion.** For any quasicategory `U`, vertex `x₀ : Δ⁰ ⟶ U`,
simplicial set `K`, and homotopy `H : Δ¹ ⊗ K ⟶ U`, if the fiber restriction map
`U_{/H|_x} ×_U {x₀} ⟶ U_{/H|_{1,x}} ×_U {x₀}` is a trivial Kan fibration at every vertex `x ∈ K₀`,
then the global fiber restriction map `U_{/H} ×_U {x₀} ⟶ U_{/H|_1} ×_U {x₀}` is a trivial Kan
fibration. -/
theorem trivialKanFibrations_fiberIntervalRestrict {K U : SSet.{u}} [U.Quasicategory]
    (x₀ : (Δ[0] : SSet.{u}) ⟶ U) (H : (Δ[1] : SSet.{u}) ⊗ K ⟶ U)
    (hpt : ∀ x : K _⦋0⦌, trivialKanFibrations
      (simplicialOvercategoryFiberRestrict
        (p := ((Δ[1] : SSet.{u}) ◁ SSet.const x) ≫ H)
        (r := SSet.const x ≫ leftCylinderEndpoint 1 K ≫ H)
        (leftCylinderEndpoint 1 (Δ[0] : SSet.{u}))
        (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀)) :
    trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := H) (r := leftCylinderEndpoint 1 K ≫ H)
        (leftCylinderEndpoint 1 K) rfl x₀) := by
  let R := SSet.relativeCellComplex K
  let cK : Cocone R.F :=
    { pt := K
      ι :=
        { app := fun n ↦ (skOf K n).ι
          naturality := fun _ _ f ↦
            (Subcomplex.homOfLE_ι ((SSet.skeletonOfMono (emptyInc K)).monotone (leOfHom f))).trans
              (Category.comp_id _).symm } }
  have hcK : IsColimit cK := R.isColimit
  let cCylK : Cocone (R.F ⋙ MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})) :=
    (MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})).mapCocone cK
  have hcCylK : IsColimit cCylK :=
    isColimitOfPreserves (MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})) hcK
  let hLimCyl := isLimit_fiberConeOfCocone cCylK hcCylK H x₀
  let hLim1 := isLimit_fiberConeOfCocone cK hcK (leftCylinderEndpoint 1 K ≫ H) x₀
  rw [trivialKanFibrations_iff]
  intro m
  constructor
  intro u v sq
  let πCyl (n : ℕ) : simplicialOvercategoryFiber H x₀ ⟶
      simplicialOvercategoryFiber (((Δ[1] : SSet.{u}) ◁ (skOf K n).ι) ≫ H) x₀ :=
    simplicialOvercategoryFiberRestrict ((Δ[1] : SSet.{u}) ◁ (skOf K n).ι) rfl x₀
  let π1 (n : ℕ) : simplicialOvercategoryFiber (leftCylinderEndpoint 1 K ≫ H) x₀ ⟶
      simplicialOvercategoryFiber ((skOf K n).ι ≫ leftCylinderEndpoint 1 K ≫ H) x₀ :=
    simplicialOvercategoryFiberRestrict (skOf K n).ι rfl x₀
  let Stage (n : ℕ) :=
    { l : (Δ[m] : SSet.{u}) ⟶
        simplicialOvercategoryFiber (((Δ[1] : SSet.{u}) ◁ (skOf K n).ι) ≫ H) x₀ //
      (SSet.boundary m).ι ≫ l = u ≫ πCyl n ∧
      l ≫ simplicialOvercategoryFiberRestrict
        (p := ((Δ[1] : SSet.{u}) ◁ (skOf K n).ι) ≫ H)
        (r := (skOf K n).ι ≫ leftCylinderEndpoint 1 K ≫ H)
        (leftCylinderEndpoint 1 (skOf K n : SSet.{u}))
        (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀ =
      v ≫ π1 n }
  have hStage0 : Stage 0 := by
    have hz : skOf K 0 = ⊥ :=
      (SSet.skeletonOfMono_zero (emptyInc K)).trans (Subfunctor.range_ι _)
    let I0 : IsInitial (skOf K 0 : SSet.{u}) :=
      (SSet.Subcomplex.isInitialBot (X := K)).ofIso (Subcomplex.eqToIso hz.symm)
    let ICyl0 : IsInitial ((Δ[1] : SSet.{u}) ⊗ (skOf K 0 : SSet.{u})) :=
      IsInitial.ofUniqueHom
        (fun Y ↦ (isColimitOfPreserves (MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})) I0).desc
          { pt := Y, ι := { app := fun j ↦ j.as.elim, naturality := fun j _ _ ↦ j.as.elim } })
        (fun Y m ↦ (isColimitOfPreserves (MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})) I0).uniq
          { pt := Y, ι := { app := fun j ↦ j.as.elim, naturality := fun j _ _ ↦ j.as.elim } } m
          (fun j ↦ j.as.elim))
    let T1 := isTerminal_simplicialOvercategoryFiber_of_isInitial ICyl0
      (((Δ[1] : SSet.{u}) ◁ (skOf K 0).ι) ≫ H) x₀
    let T2 := isTerminal_simplicialOvercategoryFiber_of_isInitial I0
      ((skOf K 0).ι ≫ leftCylinderEndpoint 1 K ≫ H) x₀
    exact ⟨T1.from _, T1.hom_ext _ _, T2.hom_ext _ _⟩
  have hStep : ∀ (n : ℕ) (s : Stage n),
      { s' : Stage (n + 1) //
        s'.val ≫ simplicialOvercategoryFiberRestrict
          (p := ((Δ[1] : SSet.{u}) ◁ (skOf K (n + 1)).ι) ≫ H)
          (r := ((Δ[1] : SSet.{u}) ◁ (skOf K n).ι) ≫ H)
          ((Δ[1] : SSet.{u}) ◁ r (emptyInc K) n)
          (by rw [← Category.assoc, ← whiskerLeft_comp, Subcomplex.homOfLE_ι]) x₀ = s.val } := by
    intro n s
    let Hn1 := ((Δ[1] : SSet.{u}) ◁ (skOf K (n + 1)).ι) ≫ H
    have hRn : r (emptyInc K) n ≫ (skOf K (n + 1)).ι = (skOf K n).ι := Subcomplex.homOfLE_ι _
    have hPo := IsPushout.of_hasPushout (leftCylinderEndpoint 1 (skOf K n : SSet.{u})) (r (emptyInc K) n)
    have hPb := isPullback_simplicialOvercategoryFiberRestrict_of_isPushout hPo
      (p := cornerCylMap (r (emptyInc K) n) ≫ Hn1)
      (pB := ((Δ[1] : SSet.{u}) ◁ (skOf K n).ι) ≫ H)
      (pD := (skOf K (n + 1)).ι ≫ leftCylinderEndpoint 1 K ≫ H)
      (pA := (skOf K n).ι ≫ leftCylinderEndpoint 1 K ≫ H)
      (by dsimp only [Hn1]; rw [cornerCylMap_inl_assoc, ← Category.assoc, ← whiskerLeft_comp, hRn])
      (by dsimp only [Hn1]; rw [cornerCylMap_inr_assoc, ← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc])
      (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc])
      (by rw [← Category.assoc, hRn]) x₀
    let vQ : (Δ[m] : SSet.{u}) ⟶ simplicialOvercategoryFiber (cornerCylMap (r (emptyInc K) n) ≫ Hn1) x₀ :=
      hPb.lift s.val (v ≫ π1 (n + 1)) (by
        rw [s.property.2, Category.assoc]
        congr 1
        dsimp only [π1]
        rw [fiberRestrict_comp (r (emptyInc K) n) (skOf K (n + 1)).ι rfl (by rw [← Category.assoc, hRn])
          (by rw [hRn]) x₀]
        exact fiberRestrict_congr hRn.symm _ _ x₀)
    have hsqQ : CommSq (u ≫ πCyl (n + 1))
        (SSet.boundary m).ι
        (simplicialOvercategoryFiberRestrict (p := Hn1) (r := cornerCylMap (r (emptyInc K) n) ≫ Hn1)
          (cornerCylMap (r (emptyInc K) n)) rfl x₀) vQ := ⟨by
      apply hPb.hom_ext
      · dsimp only [vQ]
        rw [Category.assoc (SSet.boundary m).ι, hPb.lift_fst, Category.assoc u, Category.assoc u,
          Category.assoc (πCyl (n + 1))]
        have h1 : simplicialOvercategoryFiberRestrict (cornerCylMap (r (emptyInc K) n)) rfl x₀ ≫
            simplicialOvercategoryFiberRestrict (p := cornerCylMap (r (emptyInc K) n) ≫ Hn1)
              (r := ((Δ[1] : SSet.{u}) ◁ (skOf K n).ι) ≫ H) (pushout.inl _ _)
              (by dsimp only [Hn1]; rw [cornerCylMap_inl_assoc, ← Category.assoc, ← whiskerLeft_comp, hRn]) x₀ =
            simplicialOvercategoryFiberRestrict ((Δ[1] : SSet.{u}) ◁ r (emptyInc K) n)
              (by rw [← Category.assoc, ← whiskerLeft_comp, hRn]) x₀ := by
          rw [fiberRestrict_comp _ _ rfl _ (by rw [cornerCylMap_inl, ← Category.assoc, ← whiskerLeft_comp, hRn]) x₀]
          exact fiberRestrict_congr (cornerCylMap_inl (r (emptyInc K) n)) _ _ x₀
        rw [h1, s.property.1]
        congr 1
        dsimp only [πCyl]
        rw [fiberRestrict_comp ((Δ[1] : SSet.{u}) ◁ r (emptyInc K) n) ((Δ[1] : SSet.{u}) ◁ (skOf K (n + 1)).ι)
          rfl (by rw [← Category.assoc, ← whiskerLeft_comp, hRn])
          (by rw [← whiskerLeft_comp, hRn]) x₀]
        exact fiberRestrict_congr (by rw [← whiskerLeft_comp, hRn]) _ _ x₀
      · dsimp only [vQ]
        rw [Category.assoc (SSet.boundary m).ι, hPb.lift_snd, Category.assoc u, Category.assoc u,
          Category.assoc (πCyl (n + 1)), ← Category.assoc (SSet.boundary m).ι v, ← sq.w,
          Category.assoc u]
        congr 1
        dsimp only [πCyl, π1]
        rw [fiberRestrict_comp (pushout.inr _ _) (cornerCylMap (r (emptyInc K) n)) rfl
            (by dsimp only [Hn1]; rw [cornerCylMap_inr_assoc, ← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc])
            (by dsimp only [Hn1]; rw [cornerCylMap_inr, ← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀,
          fiberRestrict_comp (pushout.inr _ _ ≫ cornerCylMap (r (emptyInc K) n)) ((Δ[1] : SSet.{u}) ◁ (skOf K (n + 1)).ι) rfl
            (by rw [cornerCylMap_inr, ← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc])
            (by rw [cornerCylMap_inr, ← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀,
          fiberRestrict_comp (skOf K (n + 1)).ι (leftCylinderEndpoint 1 K) rfl rfl rfl x₀]
        exact fiberRestrict_congr (by rw [cornerCylMap_inr, leftCylinderEndpoint_naturality]) _ _ x₀⟩
    have hTriv := (trivialKanFibrations_fiberIntervalRestrict_sk x₀ n K H hpt).2
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
    have hLift : HasLiftingProperty (SSet.boundary m).ι _ := hTriv _ inferInstance
    let l := Classical.choice (hLift.sq_hasLift hsqQ).exists_lift
    have hCompat : l.l ≫ simplicialOvercategoryFiberRestrict ((Δ[1] : SSet.{u}) ◁ r (emptyInc K) n)
        (by rw [← Category.assoc, ← whiskerLeft_comp, hRn]) x₀ = s.val := by
      have h1 : simplicialOvercategoryFiberRestrict (cornerCylMap (r (emptyInc K) n)) rfl x₀ ≫
          simplicialOvercategoryFiberRestrict (p := cornerCylMap (r (emptyInc K) n) ≫ Hn1)
            (r := ((Δ[1] : SSet.{u}) ◁ (skOf K n).ι) ≫ H) (pushout.inl _ _)
            (by dsimp only [Hn1]; rw [cornerCylMap_inl_assoc, ← Category.assoc, ← whiskerLeft_comp, hRn]) x₀ =
          simplicialOvercategoryFiberRestrict ((Δ[1] : SSet.{u}) ◁ r (emptyInc K) n)
            (by rw [← Category.assoc, ← whiskerLeft_comp, hRn]) x₀ := by
        rw [fiberRestrict_comp _ _ rfl _ (by rw [cornerCylMap_inl, ← Category.assoc, ← whiskerLeft_comp, hRn]) x₀]
        exact fiberRestrict_congr (cornerCylMap_inl (r (emptyInc K) n)) _ _ x₀
      rw [← h1, ← Category.assoc l.l, l.fac_right, hPb.lift_fst]
    have hBot : l.l ≫ simplicialOvercategoryFiberRestrict (leftCylinderEndpoint 1 (skOf K (n + 1) : SSet.{u}))
        (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀ =
        v ≫ π1 (n + 1) := by
      have h2 : simplicialOvercategoryFiberRestrict (cornerCylMap (r (emptyInc K) n)) rfl x₀ ≫
          simplicialOvercategoryFiberRestrict (p := cornerCylMap (r (emptyInc K) n) ≫ Hn1)
            (r := (skOf K (n + 1)).ι ≫ leftCylinderEndpoint 1 K ≫ H) (pushout.inr _ _)
            (by dsimp only [Hn1]; rw [cornerCylMap_inr_assoc, ← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀ =
          simplicialOvercategoryFiberRestrict (leftCylinderEndpoint 1 (skOf K (n + 1) : SSet.{u}))
            (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀ := by
        rw [fiberRestrict_comp _ _ rfl _ (by rw [cornerCylMap_inr, ← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀]
        exact fiberRestrict_congr (cornerCylMap_inr (r (emptyInc K) n)) _ _ x₀
      rw [← h2, ← Category.assoc l.l, l.fac_right, hPb.lift_snd]
    exact ⟨⟨l.l, l.fac_left, hBot⟩, hCompat⟩
  let seq : ∀ n : ℕ, Stage n := Nat.rec hStage0 (fun n s ↦ (hStep n s).val)
  have hSeqStep (n : ℕ) :
      (seq (n + 1)).val ≫ simplicialOvercategoryFiberRestrict ((Δ[1] : SSet.{u}) ◁ r (emptyInc K) n)
        (by rw [← Category.assoc, ← whiskerLeft_comp, Subcomplex.homOfLE_ι]) x₀ = (seq n).val :=
    (hStep n (seq n)).property
  have hSeqNat : ∀ {j k : ℕ} (hjk : j ≤ k),
      (seq k).val ≫ (fiberDiagramOfCocone cCylK H x₀).map (homOfLE hjk).op = (seq j).val := by
    intro j k hjk
    induction k with
    | zero =>
      have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
      subst hj
      have h1 : (homOfLE hjk).op = 𝟙 (Opposite.op 0) := Subsingleton.elim _ _
      rw [h1, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    | succ k ih =>
      by_cases h : j ≤ k
      · have hfac : (homOfLE hjk).op = (homOfLE (Nat.le_succ k)).op ≫ (homOfLE h).op :=
          Subsingleton.elim _ _
        rw [hfac, CategoryTheory.Functor.map_comp]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (fiberDiagramOfCocone cCylK H x₀).map (homOfLE h).op) (hSeqStep k)).trans
            (ih h))
      · have hj : j = k + 1 := by omega
        subst hj
        have h1 : (homOfLE hjk).op = 𝟙 (Opposite.op (k + 1)) := Subsingleton.elim _ _
        rw [h1, CategoryTheory.Functor.map_id]
        exact Category.comp_id _
  let coneL : Cone (fiberDiagramOfCocone cCylK H x₀) :=
    { pt := (Δ[m] : SSet.{u})
      π :=
        { app := fun j ↦ (seq j.unop).val
          naturality := fun j k f ↦
            (Category.id_comp _).trans (hSeqNat (leOfHom f.unop)).symm } }
  let l : (Δ[m] : SSet.{u}) ⟶ simplicialOvercategoryFiber H x₀ := hLimCyl.lift coneL
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply hLimCyl.hom_ext
    intro j
    rw [Category.assoc, hLimCyl.fac]
    exact (seq j.unop).property.1
  · apply hLim1.hom_ext
    intro j
    let n := j.unop
    have hComm : simplicialOvercategoryFiberRestrict (leftCylinderEndpoint 1 K) rfl x₀ ≫ π1 n =
        πCyl n ≫ simplicialOvercategoryFiberRestrict
          (p := ((Δ[1] : SSet.{u}) ◁ (skOf K n).ι) ≫ H)
          (r := (skOf K n).ι ≫ leftCylinderEndpoint 1 K ≫ H)
          (leftCylinderEndpoint 1 (skOf K n : SSet.{u}))
          (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀ := by
      dsimp only [π1, πCyl]
      rw [fiberRestrict_comp (skOf K n).ι (leftCylinderEndpoint 1 K) rfl rfl rfl x₀,
        fiberRestrict_comp (leftCylinderEndpoint 1 (skOf K n : SSet.{u})) ((Δ[1] : SSet.{u}) ◁ (skOf K n).ι) rfl
          (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc])
          (by rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]) x₀]
      exact fiberRestrict_congr (leftCylinderEndpoint_naturality 1 (skOf K n).ι).symm _ _ x₀
    change (l ≫ simplicialOvercategoryFiberRestrict (leftCylinderEndpoint 1 K) rfl x₀) ≫ π1 n =
      v ≫ π1 n
    rw [Category.assoc l, hComm, ← Category.assoc l]
    have hfac : l ≫ πCyl n = (seq n).val := hLimCyl.fac coneL j
    rw [hfac]
    exact (seq n).property.2

end FiberIntervalInduction

end

end HigherToposTheory.Chapter5.ArrowLimits
