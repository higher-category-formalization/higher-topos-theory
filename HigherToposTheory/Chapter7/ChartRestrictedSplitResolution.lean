module

public import HigherToposTheory.Chapter7.HypercoverIndex
public import HigherToposTheory.Chapter7.SplitHypercoverResolution
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

import all HigherToposTheory.Chapter7.SplitHypercoverResolution

/-!
# Split resolutions using a cover-dense family of charts

Use the existing selected-cell assembly on the original site, allowing cells only over
objects in a specified cover-dense full subcategory. The literal resolution still has
local boundary lifts in every degree. Its levels exhibit the selected chart summands.

The chart-only lift and summand readback generalize the finite-disjoint étale receiver
`DisjointEtaleChartResolution` at `84cbab00`.
-/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SplitHypercoverResolution.ChartRestricted

open HypercoverFiniteRefinement HypercoverIndex StrictLocalLifting

universe u

variable {C : Type u} [SmallCategory C] (P : ObjectProperty C)

private def selection (B : Cᵒᵖ ⥤ SSet.{u}) : Assembly.Selection B :=
  fun S n ↦
    { indices := Σ T : P.FullSubcategory, Σ β : (∂Δ[n] : SSet.{u}) ⟶ S.X.obj (op T.obj),
        {b : Δ[n] ⟶ B.obj (op T.obj) // β ≫ S.r.app (op T.obj) = (SSet.boundary n).ι ≫ b}
      cell := fun c ↦ ⟨c.1.obj, c.2.1, c.2.2⟩ }

/-- The original assembly with attachments restricted to the specified charts. -/
def resolution (B : Cᵒᵖ ⥤ SSet.{u}) : Cᵒᵖ ⥤ SSet.{u} :=
  Assembly.resolution B (selection P B)

/-- The actual map from the chart resolution to the original presheaf. -/
def toBase (B : Cᵒᵖ ⥤ SSet.{u}) : resolution P B ⟶ B :=
  Assembly.toBase B (selection P B)

/-- Every boundary problem over a selected chart has a strict filler satisfying both equations. -/
theorem lift_on_chart (B : Cᵒᵖ ⥤ SSet.{u}) (T : P.FullSubcategory) (n : ℕ)
    (β : (∂Δ[n] : SSet.{u}) ⟶ (resolution P B).obj (op T.obj))
    (b : Δ[n] ⟶ B.obj (op T.obj))
    (h : β ≫ (toBase P B).app (op T.obj) = (SSet.boundary n).ι ≫ b) :
    ∃ l : Δ[n] ⟶ (resolution P B).obj (op T.obj),
      (SSet.boundary n).ι ≫ l = β ∧ l ≫ (toBase P B).app (op T.obj) = b := by
  let sel := selection P B
  obtain ⟨β', hβ'⟩ := exists_boundary_lift ((Assembly.stageι B sel n).app (op T.obj))
    (fun m ↦ Assembly.stageι_injective n _ m)
    (fun m hm ↦ Assembly.stageι_surjective n _ (op ⦋m⦌) hm) β
  have hs : β' ≫ (Assembly.stage B sel n).r.app (op T.obj) = (SSet.boundary n).ι ≫ b := by
    change β ≫ (Assembly.toBase B sel).app (op T.obj) = _ at h
    rw [← Assembly.stageι_toBase, NatTrans.comp_app, ← Category.assoc, hβ']
    exact h
  let c : (sel (Assembly.stage B sel n) n).indices := ⟨T, β', b, hs⟩
  obtain ⟨fac₀, fac₁⟩ := Assembly.cell_lift (sel := sel) c
  exact ⟨_, fac₀.trans hβ', fac₁⟩

/-- Cover density turns the actual chart fillers into local fillers on the original site. -/
theorem toBase_local (J : GrothendieckTopology C) [P.ι.IsCoverDense J]
    (B : Cᵒᵖ ⥤ SSet.{u}) : StrictLocalAcyclic J (toBase P B) := by
  intro n
  rw [locallyLift_iff_exists]
  intro T β b h
  refine ⟨Sieve.coverByImage P.ι T, P.ι.is_cover_of_isCoverDense J T, fun V g hg ↦ ?_⟩
  rcases hg with ⟨⟨U, s, t, rfl⟩⟩
  change V ⟶ U.obj at s
  change U.obj ⟶ T at t
  let W := resolution P B
  let p := toBase P B
  have hs : (β ≫ W.map t.op) ≫ p.app (op U.obj) =
      (SSet.boundary n).ι ≫ (b ≫ B.map t.op) := by
    rw [Category.assoc, p.naturality, ← Category.assoc]
    exact (congrArg (· ≫ B.map t.op) h).trans (Category.assoc _ _ _)
  obtain ⟨l, h₀, h₁⟩ := lift_on_chart P B U n _ _ hs
  refine ⟨l ≫ W.map s.op, ?_, ?_⟩
  · change (SSet.boundary n).ι ≫ l ≫ W.map s.op = β ≫ W.map ((s ≫ t).op)
    rw [← Category.assoc, h₀, Category.assoc, op_comp, Functor.map_comp]
  · change (l ≫ W.map s.op) ≫ p.app (op V) = b ≫ B.map ((s ≫ t).op)
    rw [Category.assoc, p.naturality, ← Category.assoc, h₁, Category.assoc, op_comp, Functor.map_comp]

/-- Each level is a coproduct of representables of the specified chart objects. -/
@[expose]
def ChartGenerated (B : Cᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∀ m : ℕ, ∃ (I : Type u) (U : I → P.FullSubcategory),
    Nonempty ((levels B).obj (op ⦋m⦌) ≅ ∐ fun i ↦ yoneda.obj (U i).obj)

/-- Read the original simplices as degeneracies of the selected chart cells. -/
theorem resolution_generated (B : Cᵒᵖ ⥤ SSet.{u}) : ChartGenerated P (resolution P B) := by
  intro m
  let sel := selection P B
  let I := Σ k, Σ _ : (sel (Assembly.stage B sel k) k).indices,
    {A : ⦋m⦌ ⟶ ⦋k⦌ // Function.Surjective A.toOrderHom}
  let U : I → P.FullSubcategory := fun i ↦ i.2.1.1
  let W := (levels (Assembly.resolution B sel)).obj (op ⦋m⦌)
  let x (i : I) : W.obj (op (U i).obj) :=
    ((Assembly.stageι B sel (i.1 + 1)).app _).app _
      (Sum.inr ⟨i.2.1, 𝟙 _, i.2.2⟩ : _ ⊕ _)
  let c : Cofan (fun i : I ↦ yoneda.obj (U i).obj) :=
    Cofan.mk W (fun i ↦ CategoryTheory.yonedaEquiv.symm (x i))
  refine ⟨I, U, ⟨(isColimitOfBijective c (fun V ↦ ?_)).coconePointUniqueUpToIso (colimit.isColimit _)⟩⟩
  let e : (Σ i : I, V.unop ⟶ (U i).obj) ≃
      Σ k, Assembly.CellSimplices B sel k V (op ⦋m⦌) :=
    { toFun := fun y ↦ ⟨y.1.1, y.1.2.1, y.2, y.1.2.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1, y.2.2.2⟩, y.2.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine bijective_of_eq_comp (Assembly.cellDecomp B sel V (op ⦋m⦌)) e
    (Assembly.cellDecomp_bijective (B := B) (sel := sel) V _) ?_
  rintro ⟨⟨k, i, A, hA⟩, g⟩
  change ((Assembly.resolution B sel).map g.op).app (op ⦋m⦌)
      (((Assembly.stageι B sel (k + 1)).app _).app _ (Sum.inr ⟨i, 𝟙 _, A, hA⟩ : _ ⊕ _)) = _
  refine (Assembly.stageι_naturality_apply (k + 1) g.op _ _).trans ?_
  change ((Assembly.stageι B sel (k + 1)).app V).app _ (Sum.inr ⟨i, g ≫ 𝟙 _, A, hA⟩ : _ ⊕ _) =
    ((Assembly.stageι B sel (k + 1)).app V).app _ (Sum.inr ⟨i, g, A, hA⟩ : _ ⊕ _)
  exact congrArg (fun k' ↦ ((Assembly.stageι B sel (k + 1)).app V).app (op ⦋m⦌)
    (Sum.inr ⟨i, k', A, hA⟩ : _ ⊕ _)) (Category.comp_id g)

/-- Resolving an original strict local acyclic augmentation yields a split hypercover. -/
theorem isSplitHypercover_toBase (J : GrothendieckTopology C) [P.ι.IsCoverDense J]
    {B : Cᵒᵖ ⥤ SSet.{u}} {T : C} (q : B ⟶ representableSSet T) (hq : StrictLocalAcyclic J q) :
    IsSplitHypercover J (toBase P B ≫ q) :=
  ⟨⟨(toBase_local P J B).comp hq, Assembly.levels_isCoproduct⟩,
    Assembly.splitting _ _, Assembly.nondegenerate_isCoproduct⟩

/-- The resolution of a given original split hypercover, with its original augmentation. -/
def refinementStage (J : GrothendieckTopology C) [P.ι.IsCoverDense J] {T : C}
    (a : Index (ObjectClass.split J T)) : Index (ObjectClass.split J T) :=
  ofAugmentation (ObjectClass.split J T) (toBase P a.obj.left ≫ a.obj.hom)
    (isSplitHypercover_toBase P J a.obj.hom a.property.1.1)

/-- The actual refinement map in the original strict index. -/
def refinement (J : GrothendieckTopology C) [P.ι.IsCoverDense J] {T : C}
    (a : Index (ObjectClass.split J T)) : refinementStage P J a ⟶ a :=
  ObjectProperty.homMk (Over.homMk (toBase P a.obj.left) rfl)

/-- Every original split hypercover admits an actual strict local acyclic refinement
from a split hypercover generated by the chosen chart family. -/
theorem exists_chartGenerated_refinement (J : GrothendieckTopology C) [P.ι.IsCoverDense J] {T : C}
    (a : Index (ObjectClass.split J T)) :
    ∃ (w : Index (ObjectClass.split J T)) (r : w ⟶ a),
      ChartGenerated P w.obj.left ∧ StrictLocalAcyclic J r.hom.left :=
  ⟨refinementStage P J a, refinement P J a, resolution_generated P a.obj.left, toBase_local P J _⟩

end HigherToposTheory.SplitHypercoverResolution.ChartRestricted
