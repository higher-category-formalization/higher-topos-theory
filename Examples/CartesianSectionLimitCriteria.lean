module

import HigherToposTheory.Chapter5.CartesianSectionLimitCriteria
import HigherToposTheory.Chapter2.JoyalNotRightProper
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.TruncatedMorphisms
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Moving examples and refutation witness for HTT Remark 5.4.7.14

This module provides three independent witnesses exercising the exported theorems of
`HigherToposTheory/Chapter5/CartesianSectionLimitCriteria.lean`:

1. **Moving varying-fiber positive witness (`sourceEvaluation : Fun(Δ¹, Δ¹) ⟶ Δ¹`).**
   The source evaluation `arrowEndpoint Δ[1] 0` is a Cartesian (hence categorical and locally
   Cartesian) fibration over `Δ¹` whose fiber over `0` has at least two distinct vertices
   (`0 → 0` and `0 → 1`, proved in `sourceEvaluation_fiberZero_nontrivial`) while its fiber over
   `1` is a subsingleton (`1 → 1`, proved in `sourceEvaluation_fiberOne_subsingleton`). Applying
   `locallyCartesianSectionsStatement` to `allQuasicategories` shows that
   `markedCartesianSections sourceEvaluation E` is a quasicategory for every marking `E`
   (including `E = {𝟙 Δ¹}`), and `isLocallyCocartesianFibration_op_iff` verifies that
   `opFunctor.map sourceEvaluation` is locally coCartesian.

2. **Moving marking-reversal and negative control (`Δ¹ ⊗ Δ² ⟶ Δ²` with `E = {δ 2}`).**
   For the Cartesian fibration `prodProj2 = snd Δ[1] Δ[2] : Δ¹ ⊗ Δ² ⟶ Δ²` marked at the single
   edge `δ 2 : Δ¹ ⟶ Δ²` (`0 → 1`), sections correspond to monotone triples `(a₀, a₁, a₂) ∈ {0, 1}³`:
   - `sectionOfMap g000` and `sectionOfMap g001` lie in `markedCartesianSections prodProj2 {δ 2}`
     (`section000_mem_markedCartesianSections`, `section001_mem_markedCartesianSections`), joined by
     a lifted non-identity 1-simplex `markedEdge000To001` whose `markedCartesianSectionsEvaluation`
     at vertex `2` has distinct endpoints (`markedEdge000To001_eval2_distinct`) while its
     evaluation at vertex `0` has equal endpoints (`markedEdge000To001_eval0_eq`).
   - **Negative control**: `sectionOfMap g011` is a section of `prodProj2`, yet fails the marking
     at `δ 2` (`section011_not_mem_markedCartesianSections`).
   - **Marking-reversal control**: under `stdSimplex.opIso ⦋2⦌`, `opEdgeMap (stdSimplex.δ 2)` is
     `stdSimplex.δ 0` (`1 → 2`), strictly distinct from `stdSimplex.δ 2`
     (`opEdgeMap_delta_two_eq_delta_zero`, `delta_zero_ne_delta_two`), and
     `markedCartesianSectionsOpIso` + `markedCartesianSectionsEvaluation_op_comm` intertwine the
     marked subcategory and its vertex evaluations.
   (This `[2] × [1] → [2]` marking-reversal control adapts the example suggested by `Yonoha` on
   Hub #3818:
   https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3818#issuecomment-8020917213.)

3. **Concrete `u = 0` refutation witness for the literal printed non-replete Remark 5.4.7.14.**
   Instantiates `not_printedLocallyCartesianSectionsStatement.{0}` on `doubleExponentialSpec.{0}`
   and `counterexampleProjection.{0}` with `E = ∅` (`example_counterexample`, `example_not_printed`).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.LocallyCocartesianSectionsNonRepleteCounterexample
open scoped Simplicial

namespace HigherToposTheory.Examples.CartesianSectionLimitCriteria

noncomputable section

universe u

/-! ### `Ĉat∞` as a `LimitClosedCatSubcategory` -/

private theorem quasicategory_of_isLimit_fan {I : Type u} {D : I → SSet.{u}} {c : Fan D}
    (hc : IsLimit c) (hD : ∀ i, (D i).Quasicategory) : c.pt.Quasicategory := by
  constructor
  intro n i σ₀ h0 hn
  choose σ hσ using fun j ↦ (hD j).hornFilling' (σ₀ ≫ c.proj j) h0 hn
  refine ⟨Fan.IsLimit.lift hc σ, Fan.IsLimit.hom_ext hc _ _ fun j ↦ ?_⟩
  rw [hσ j, Category.assoc, Fan.IsLimit.fac]

private theorem quasicategory_of_isLimit_tower {F : ℕᵒᵖ ⥤ SSet.{u}} {c : Cone F} (hc : IsLimit c)
    (h₀ : (F.obj (op 0)).Quasicategory)
    (h : ∀ n, categoricalFibrations (F.map (homOfLE (Nat.le_succ n)).op)) :
    c.pt.Quasicategory := by
  let := h₀
  have hπ : InnerFibration (c.π.app (op 0)) := by
    rw [innerFibration_iff]
    intro X Y i hi
    have liftOp : HasLiftingProperty ((coconeRightOpOfCone c).ι.app (⊥ : ℕ)) i.op :=
      HasLiftingProperty.transfiniteComposition.hasLiftingProperty_ι_app_bot
        (hc := isColimitCoconeRightOpOfCone F hc) (fun n _ ↦
          ((innerFibration_iff _).1 (((quasicategoryIsofibrations_iff _).1
            (categoricalFibrations_le_quasicategoryIsofibrations _ (h n))).1) i hi).op)
    exact liftOp.unop
  exact quasicategory_of_innerFibration (c.π.app (op 0))

/-- `Ĉat∞` itself, presented by all quasicategories and all functors between them. -/
def allQuasicategories : LimitClosedCatSubcategory.{u, u} where
  Obj X := X.Quasicategory
  Mor _ := True
  quasicategory_of_obj h := h
  mor_id _ := trivial
  mor_comp _ _ := trivial
  obj_of_categoricalEquivalence _ _ hY _ := hY
  mor_of_categoricalEquivalence _ _ _ _ := trivial
  mor_congr _ _ := trivial
  product hc hD := ⟨quasicategory_of_isLimit_fan hc hD, fun _ ↦ trivial, fun _ _ ↦ by simp⟩
  pullback sq hg hA _ _ _ _ := by
    let := hA
    exact ⟨(quasicategory_and_isofibration_of_isPullback sq.flip
      (categoricalFibrations_le_quasicategoryIsofibrations _ hg)).1, trivial, trivial,
      fun _ _ ↦ by simp⟩
  tower hc hF hfib _ :=
    ⟨quasicategory_of_isLimit_tower hc (hF 0) hfib, fun _ ↦ trivial, fun _ _ ↦ by simp⟩
  obj_arrow h := by
    let := h
    infer_instance
  mor_arrow_iff _ _ _ := by simp

/-! ### 1. Moving varying-fiber positive witness: `sourceEvaluation : Fun(Δ¹, Δ¹) ⟶ Δ¹` -/

/-- The source evaluation `Fun(Δ¹, Δ¹) ⟶ Δ¹`. Its fiber over `0` has two distinct objects
(`0 → 0` and `0 → 1`), while its fiber over `1` has a single object (`1 → 1`). -/
abbrev sourceEvaluation : (ihom (Δ[1] : SSet.{u})).obj Δ[1] ⟶ Δ[1] :=
  LeanFormalizations.Quasicategories.arrowEndpoint (Δ[1] : SSet.{u}) 0

theorem isCartesianFibration_sourceEvaluation :
    IsCartesianFibration sourceEvaluation.{u} := by
  have h := (isBifibration_arrowEndpoint (Δ[1] : SSet.{u})).isCartesianFibration_snd
  rwa [CartesianMonoidalCategory.lift_snd] at h

theorem categoricalFibrations_sourceEvaluation :
    categoricalFibrations sourceEvaluation.{u} :=
  categoricalFibrations_stdSimplex_of_quasicategory _

theorem isLocallyCartesianFibration_sourceEvaluation :
    IsLocallyCartesianFibration sourceEvaluation.{u} :=
  isCartesianFibration_sourceEvaluation.isLocallyCartesianFibration

/-- Under opposition, `sourceEvaluation` becomes a locally coCartesian fibration. -/
theorem isLocallyCocartesianFibration_op_sourceEvaluation :
    IsLocallyCocartesianFibration (opFunctor.map sourceEvaluation.{u}) :=
  (isLocallyCocartesianFibration_op_iff sourceEvaluation.{u}).2
    isLocallyCartesianFibration_sourceEvaluation

private theorem arrowEndpoint_zero_vertex (a : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    SSet.yonedaEquiv.symm (functionSpaceVertexEquiv Δ[1] Δ[1] a) ≫ sourceEvaluation.{u} =
      stdSimplex.δ (1 : Fin 2) ≫ a := by
  have h0 : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) Δ[1] a) =
      curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ a) := by
    apply uncurry_injective
    rw [uncurry_curry]
    have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [hc, Category.id_comp] using
      LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint a (Δ[0] : SSet.{u})
  rw [h0, sourceEvaluation, curry_arrowEndpoint 0 (fst (Δ[1] : SSet.{u}) Δ[0] ≫ a),
    ← Category.assoc]
  have h1 : leftCylinderEndpoint (0 : Fin 2) (Δ[0] : SSet.{u}) ≫ fst (Δ[1] : SSet.{u}) Δ[0] =
      stdSimplex.δ (1 : Fin 2) := by
    simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
  rw [h1]

/-- The fiber of `sourceEvaluation` over `0` has at least two distinct vertices (`0 → 0` and
`0 → 1`). -/
theorem sourceEvaluation_fiberZero_nontrivial :
    ∃ x y : (vertexSections sourceEvaluation.{u} (stdSimplex.obj₀Equiv.symm 0)) _⦋0⦌, x ≠ y := by
  let v0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0)
  let mkV (a : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (ha : stdSimplex.δ (1 : Fin 2) ≫ a = v0) :
      (vertexSections sourceEvaluation.{u} (stdSimplex.obj₀Equiv.symm 0)) _⦋0⦌ :=
    SSet.yonedaEquiv
      ((sectionSpaceHomEquiv sourceEvaluation.{u} v0 (Δ[0] : SSet.{u})).symm
        ⟨fst (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            SSet.yonedaEquiv.symm (functionSpaceVertexEquiv Δ[1] Δ[1] a), by
          rw [Category.assoc, arrowEndpoint_zero_vertex, ha]⟩)
  have h00 : stdSimplex.δ (1 : Fin 2) ≫
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = v0 := by
    rw [SSet.comp_const]; exact (SSet.yonedaEquiv_symm_zero _).symm
  have h01 : stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u}) = v0 := by
    rw [Category.comp_id, stdSimplex.δ_one_eq_const]; exact (SSet.yonedaEquiv_symm_zero _).symm
  refine ⟨mkV (SSet.const (stdSimplex.obj₀Equiv.symm 0)) h00, mkV (𝟙 _) h01, ?_⟩
  intro heq
  have h1 := congrArg (fun z ↦ (sectionSpaceHomEquiv sourceEvaluation.{u} v0 (Δ[0] : SSet.{u})
    (SSet.yonedaEquiv.symm z)).val) heq
  simp only [mkV, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1
  have h2 := congrArg (fun f ↦ lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})) ≫ f) h1
  simp only [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] at h2
  have h3 := congrArg (fun g ↦ (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) Δ[1]).symm
    (SSet.yonedaEquiv g)) h2
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h3
  have h4 := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 1) h3
  exact absurd h4 (by decide)

/-- The fiber of `sourceEvaluation` over `1` is a subsingleton (`1 → 1`). -/
theorem sourceEvaluation_fiberOne_subsingleton :
    Subsingleton ((vertexSections sourceEvaluation.{u} (stdSimplex.obj₀Equiv.symm 1)) _⦋0⦌) := by
  let v1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1)
  constructor
  intro x y
  apply SSet.yonedaEquiv.symm.injective
  apply (sectionSpaceHomEquiv sourceEvaluation.{u} v1 (Δ[0] : SSet.{u})).injective
  apply Subtype.ext
  let e00 : (Δ[0] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) ≅ Δ[0] :=
    (IsTerminal.ofUniqueHom (fun _ ↦ lift (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from _)) (fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _))).uniqueUpToIso stdSimplex.isTerminalObj₀
  apply (cancel_epi e00.inv).1
  have huniq (z : (vertexSections sourceEvaluation.{u} (stdSimplex.obj₀Equiv.symm 1)) _⦋0⦌) :
      e00.inv ≫ (sectionSpaceHomEquiv sourceEvaluation.{u} v1 (Δ[0] : SSet.{u})
        (SSet.yonedaEquiv.symm z)).val =
        SSet.yonedaEquiv.symm (functionSpaceVertexEquiv Δ[1] Δ[1]
          (SSet.const (stdSimplex.obj₀Equiv.symm 1))) := by
    let g := e00.inv ≫ (sectionSpaceHomEquiv sourceEvaluation.{u} v1 (Δ[0] : SSet.{u})
      (SSet.yonedaEquiv.symm z)).val
    let a : (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
      (functionSpaceVertexEquiv Δ[1] Δ[1]).symm (SSet.yonedaEquiv g)
    have hg : g = SSet.yonedaEquiv.symm (functionSpaceVertexEquiv Δ[1] Δ[1] a) := by
      simp [a]
    have hsrc : stdSimplex.δ (1 : Fin 2) ≫ a = v1 := by
      rw [← arrowEndpoint_zero_vertex a, ← hg]
      change e00.inv ≫ (sectionSpaceHomEquiv sourceEvaluation.{u} v1 (Δ[0] : SSet.{u})
        (SSet.yonedaEquiv.symm z)).val ≫ sourceEvaluation.{u} = v1
      rw [(sectionSpaceHomEquiv sourceEvaluation.{u} v1 (Δ[0] : SSet.{u})
        (SSet.yonedaEquiv.symm z)).property, ← Category.assoc]
      have hfst : e00.inv ≫ fst (Δ[0] : SSet.{u}) Δ[0] = 𝟙 (Δ[0] : SSet.{u}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hfst, Category.id_comp]
    have ha : a = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun i ↦ ?_
      have h0 : (SSet.yonedaEquiv a) 0 = 1 := by
        have hv := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 0) hsrc
        rw [stdSimplex.yonedaEquiv_δ_comp] at hv
        exact hv
      have hle : (1 : Fin 2) ≤ (SSet.yonedaEquiv a) i := by
        rw [← h0]
        exact stdSimplex.monotone_apply (SSet.yonedaEquiv a) (Fin.zero_le i)
      exact le_antisymm (Fin.le_last _) hle
    change g = _
    rw [hg, ha]
  rw [huniq x, huniq y]

/-- **HTT Remark 5.4.7.14 in `Ĉat∞`**, for the varying-fiber Cartesian fibration
`sourceEvaluation : Fun(Δ¹, Δ¹) ⟶ Δ¹`: for every set `E` of edges of `Δ¹`, the marked Cartesian
sections form a quasicategory. -/
theorem quasicategory_markedCartesianSections_sourceEvaluation
    (E : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1])) :
    (markedCartesianSections sourceEvaluation.{u} E : SSet.{u}).Quasicategory := by
  have hp := isLocallyCartesianFibration_sourceEvaluation.{u}
  let : InnerFibration sourceEvaluation.{u} := hp.innerFibration
  exact (locallyCartesianSectionsStatement.{u, u} allQuasicategories sourceEvaluation
    (fun _ ↦ inferInstance) categoricalFibrations_sourceEvaluation hp
    (fun s ↦ PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _)
    (fun _ _ _ ↦ trivial) E).1

/-- Non-empty marking `E = {𝟙 Δ¹}` on `sourceEvaluation`. -/
theorem quasicategory_markedCartesianSections_sourceEvaluation_identity :
    (markedCartesianSections sourceEvaluation.{u} {𝟙 (Δ[1] : SSet.{u})} : SSet.{u}).Quasicategory :=
  quasicategory_markedCartesianSections_sourceEvaluation _

/-- Opposition subcategory `allQuasicategories.op` satisfies `op_obj` on `Δ[1]`. -/
theorem op_allQuasicategories_stdSimplex :
    allQuasicategories.{u}.op.Obj (Δ[1] : SSet.{u}) := by
  rw [LimitClosedCatSubcategory.op_obj]
  exact LeanFormalizations.Quasicategories.quasicategory_op

/-! ### 2. Moving marking-reversal and negative control over `Δ[2]` -/

/-- The product projection `Δ¹ ⊗ Δ² ⟶ Δ²`. -/
abbrev prodProj2 : (Δ[1] : SSet.{u}) ⊗ (Δ[2] : SSet.{u}) ⟶ Δ[2] :=
  snd (Δ[1] : SSet.{u}) (Δ[2] : SSet.{u})

def g000 : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

def g001 : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.mkHom
    { toFun := fun i ↦ if i = 2 then 1 else 0
      monotone' := by decide })

def g011 : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.mkHom
    { toFun := fun i ↦ if i = 0 then 0 else 1
      monotone' := by decide })

/-- The section of `Δ¹ ⊗ Δ² ⟶ Δ²` determined by a map `g : Δ² ⟶ Δ¹`. -/
def sectionOfMap (g : (Δ[2] : SSet.{u}) ⟶ Δ[1]) :
    (sectionSpace prodProj2.{u} (𝟙 (Δ[2] : SSet.{u}))) _⦋0⦌ :=
  SSet.yonedaEquiv
    ((sectionSpaceHomEquiv prodProj2.{u} (𝟙 (Δ[2] : SSet.{u})) (Δ[0] : SSet.{u})).symm
      ⟨lift (fst (Δ[2] : SSet.{u}) Δ[0] ≫ g) (fst (Δ[2] : SSet.{u}) Δ[0]), by
        simp [prodProj2]⟩)

theorem sectionOfVertex_sectionOfMap (g : (Δ[2] : SSet.{u}) ⟶ Δ[1]) :
    sectionOfVertex prodProj2.{u} (sectionOfMap g) = lift g (𝟙 (Δ[2] : SSet.{u})) := by
  rw [sectionOfVertex]
  simp only [sectionOfMap, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd]

private theorem isCartesianEdge_sectionOfMap_of_const (g : (Δ[2] : SSet.{u}) ⟶ Δ[1])
    (e : (Δ[1] : SSet.{u}) ⟶ Δ[2]) (a : (Δ[1] : SSet.{u}) _⦋0⦌)
    (he : e ≫ g = SSet.const a) :
    HigherToposTheory.IsCartesianEdge (pullback.snd prodProj2.{u} e)
      (HigherToposTheory.sectionEdge prodProj2.{u} (sectionOfMap g) e) := by
  have hpb : IsPullback (pullback.fst prodProj2.{u} e ≫ fst (Δ[1] : SSet.{u}) Δ[2])
      (pullback.snd prodProj2.{u} e) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) := by
    refine ⟨⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ pullback.lift (lift s.fst (s.snd ≫ e)) s.snd (by simp [prodProj2]))
      (fun s ↦ by rw [pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_fst])
      (fun s ↦ pullback.lift_snd _ _ _)
      (fun s m hm₁ hm₂ ↦ by
        apply pullback.hom_ext
        · apply CartesianMonoidalCategory.hom_ext
          · simpa [Category.assoc] using hm₁
          · rw [Category.assoc, show snd (Δ[1] : SSet.{u}) Δ[2] = prodProj2.{u} from rfl,
              pullback.condition, pullback.lift_fst, CartesianMonoidalCategory.lift_snd,
              ← Category.assoc, hm₂]
        · simpa using hm₂)⟩⟩
  refine isCartesianEdge_of_isPullback hpb _ ?_
  have hcomp : HigherToposTheory.sectionEdge prodProj2.{u} (sectionOfMap g) e ≫
      pullback.fst prodProj2.{u} e ≫ fst (Δ[1] : SSet.{u}) Δ[2] = SSet.const a := by
    rw [← Category.assoc, HigherToposTheory.sectionEdge, pullback.lift_fst,
      sectionOfVertex_sectionOfMap, Category.assoc, CartesianMonoidalCategory.lift_fst, he]
  rw [hcomp]
  have : InnerFibration (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  exact isPCartesianEdge_const (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) a

/-- `sectionOfMap g000` belongs to `markedCartesianSections prodProj2 {δ 2}`. -/
theorem section000_mem_markedCartesianSections :
    sectionOfMap g000.{u} ∈
      (markedCartesianSections prodProj2.{u} {stdSimplex.δ (2 : Fin 3)}).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj_zero]
  rintro e rfl
  exact isCartesianEdge_sectionOfMap_of_const g000 (stdSimplex.δ 2) (stdSimplex.obj₀Equiv.symm 0)
    (by simp [g000, SSet.comp_const])

/-- `sectionOfMap g001` belongs to `markedCartesianSections prodProj2 {δ 2}`. -/
theorem section001_mem_markedCartesianSections :
    sectionOfMap g001.{u} ∈
      (markedCartesianSections prodProj2.{u} {stdSimplex.δ (2 : Fin 3)}).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj_zero]
  rintro e rfl
  refine isCartesianEdge_sectionOfMap_of_const g001 (stdSimplex.δ 2) (stdSimplex.obj₀Equiv.symm 0) ?_
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

/-- **Negative control**: `sectionOfMap g011` is a section of `prodProj2`, yet does NOT belong to
`markedCartesianSections prodProj2 {δ 2}` because it carries `δ 2` (`0 → 1`) to the non-Cartesian
edge `0 → 1` of `Δ¹`. -/
theorem section011_not_mem_markedCartesianSections :
    sectionOfMap g011.{u} ∉
      (markedCartesianSections prodProj2.{u} {stdSimplex.δ (2 : Fin 3)}).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj_zero]
  intro h
  have hCart : HigherToposTheory.IsCartesianEdge (pullback.snd prodProj2.{u} (stdSimplex.δ (2 : Fin 3)))
      (HigherToposTheory.sectionEdge prodProj2.{u} (sectionOfMap g011) (stdSimplex.δ (2 : Fin 3))) :=
    h (stdSimplex.δ (2 : Fin 3)) rfl
  let e : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (2 : Fin 3)
  have he : e ≫ g011 = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun i ↦ ?_
    fin_cases i <;> rfl
  let f : (Δ[1] : SSet.{u}) ⟶ pullback prodProj2.{u} e :=
    pullback.lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) e) (𝟙 _) (by simp [prodProj2])
  have hfg : stdSimplex.δ (0 : Fin 2) ≫ f =
      stdSimplex.δ (0 : Fin 2) ≫ HigherToposTheory.sectionEdge prodProj2.{u} (sectionOfMap g011) e := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [f, HigherToposTheory.sectionEdge]
        simp only [Category.assoc, pullback.lift_fst_assoc, sectionOfVertex_sectionOfMap,
          CartesianMonoidalCategory.lift_fst, he, Category.comp_id, SSet.comp_const,
          stdSimplex.δ_zero_eq_const]
      · dsimp only [f, HigherToposTheory.sectionEdge]
        simp only [Category.assoc, pullback.lift_fst_assoc, sectionOfVertex_sectionOfMap,
          CartesianMonoidalCategory.lift_snd, Category.comp_id]
    · dsimp only [f, HigherToposTheory.sectionEdge]
      simp [Category.assoc]
  obtain ⟨t, ht₀, ht₁, -⟩ := hCart.exists_triangle f hfg (stdSimplex.σ (0 : Fin 2))
    (by
      rw [stdSimplex_δ_zero_comp_σ_zero, HigherToposTheory.sectionEdge, pullback.lift_snd])
    (by
      rw [stdSimplex_δ_one_comp_σ_zero]
      exact (pullback.lift_snd _ _ _).symm)
  let τ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := t ≫ pullback.fst prodProj2.{u} e ≫ fst (Δ[1] : SSet.{u}) Δ[2]
  have h0 : SSet.yonedaEquiv τ 0 = 1 := by
    have hL : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) := by
      apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
    have hR : (stdSimplex.δ (1 : Fin 2) ≫ f) ≫ pullback.fst prodProj2.{u} e ≫ fst (Δ[1] : SSet.{u}) Δ[2] =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      dsimp only [f]
      rw [Category.assoc, pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
    have h1 := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv k 0)
      (show (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ t) ≫
          pullback.fst prodProj2.{u} e ≫ fst (Δ[1] : SSet.{u}) Δ[2] =
        (stdSimplex.δ (1 : Fin 2) ≫ f) ≫
          pullback.fst prodProj2.{u} e ≫ fst (Δ[1] : SSet.{u}) Δ[2] by rw [ht₁])
    rw [← Category.assoc (stdSimplex.δ 1), hL, Category.assoc, hR] at h1
    change (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ τ)) 0 = 1 at h1
    rwa [← SSet.yonedaEquiv_naturality] at h1
  have h1 : SSet.yonedaEquiv τ 1 = 0 := by
    have hL : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) := by
      apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
    have hR : (stdSimplex.δ (1 : Fin 2) ≫ HigherToposTheory.sectionEdge prodProj2.{u} (sectionOfMap g011) e) ≫
        pullback.fst prodProj2.{u} e ≫ fst (Δ[1] : SSet.{u}) Δ[2] =
        stdSimplex.δ (1 : Fin 2) := by
      simp only [Category.assoc, HigherToposTheory.sectionEdge, pullback.lift_fst_assoc,
        sectionOfVertex_sectionOfMap, CartesianMonoidalCategory.lift_fst, he, Category.comp_id]
    have h2 := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv k 0)
      (show (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ t) ≫
          pullback.fst prodProj2.{u} e ≫ fst (Δ[1] : SSet.{u}) Δ[2] =
        (stdSimplex.δ (1 : Fin 2) ≫ HigherToposTheory.sectionEdge prodProj2.{u} (sectionOfMap g011) e) ≫
          pullback.fst prodProj2.{u} e ≫ fst (Δ[1] : SSet.{u}) Δ[2] by rw [ht₀])
    rw [← Category.assoc (stdSimplex.δ 1), hL, Category.assoc, hR] at h2
    change (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ τ)) 0 = 0 at h2
    rwa [← SSet.yonedaEquiv_naturality] at h2
  have hle : SSet.yonedaEquiv τ 0 ≤ SSet.yonedaEquiv τ 1 :=
    stdSimplex.monotone_apply (SSet.yonedaEquiv τ) (by decide : (0 : Fin 3) ≤ 1)
  rw [h0, h1] at hle
  exact absurd hle (by decide)

/-- Non-identity 1-simplex in `sectionSpace prodProj2 (𝟙 Δ[2])` from `sectionOfMap g000` to
`sectionOfMap g001`. -/
def edge000To001 : (Δ[1] : SSet.{u}) ⟶ sectionSpace prodProj2.{u} (𝟙 (Δ[2] : SSet.{u})) :=
  let H : (Δ[2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
    { app := fun ⟨⟨_⟩⟩ ↦ TypeCat.ofHom fun p ↦
        stdSimplex.objEquiv.symm (SimplexCategory.mkHom
          { toFun := fun k ↦ if p.1 k = 2 ∧ p.2 k = 1 then 1 else 0
            monotone' := fun i j hij ↦ by
              dsimp only
              split_ifs with h1 h2 h2
              · exact le_rfl
              · exfalso
                apply h2
                exact ⟨le_antisymm (Fin.le_last _) (h1.1 ▸ stdSimplex.monotone_apply p.1 hij),
                  le_antisymm (Fin.le_last _) (h1.2 ▸ stdSimplex.monotone_apply p.2 hij)⟩
              · exact Fin.zero_le _
              · exact le_rfl })
      naturality := fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ _ ↦ by
        apply ConcreteCategory.hom_ext
        intro p
        refine stdSimplex.ext _ _ fun k ↦ ?_
        rfl }
  (sectionSpaceHomEquiv prodProj2.{u} (𝟙 (Δ[2] : SSet.{u})) (Δ[1] : SSet.{u})).symm
    ⟨lift H (fst (Δ[2] : SSet.{u}) Δ[1]), by simp [prodProj2]⟩

theorem edge000To001_src :
    stdSimplex.δ (1 : Fin 2) ≫ edge000To001.{u} = SSet.yonedaEquiv.symm (sectionOfMap g000) := by
  apply (sectionSpaceHomEquiv prodProj2.{u} (𝟙 (Δ[2] : SSet.{u})) (Δ[0] : SSet.{u})).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter]
  simp only [edge000To001, sectionOfMap, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
    apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨x, y⟩
    refine stdSimplex.ext _ _ fun k ↦ ?_
    have hy : ((stdSimplex.δ (1 : Fin 2)).app (op ⦋d⦌) y) k = 0 := by
      have : y k = 0 := Fin.eq_zero (y k)
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (y k) = 0
      rw [this]; rfl
    change (if x k = 2 ∧ ((stdSimplex.δ (1 : Fin 2)).app (op ⦋d⦌) y) k = 1 then (1 : Fin 2) else 0) = 0
    rw [hy]; simp
  · simp

theorem edge000To001_tgt :
    stdSimplex.δ (0 : Fin 2) ≫ edge000To001.{u} = SSet.yonedaEquiv.symm (sectionOfMap g001) := by
  apply (sectionSpaceHomEquiv prodProj2.{u} (𝟙 (Δ[2] : SSet.{u})) (Δ[0] : SSet.{u})).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter]
  simp only [edge000To001, sectionOfMap, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
    apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨x, y⟩
    refine stdSimplex.ext _ _ fun k ↦ ?_
    have hy : ((stdSimplex.δ (0 : Fin 2)).app (op ⦋d⦌) y) k = 1 := by
      have : y k = 0 := Fin.eq_zero (y k)
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (y k) = 1
      rw [this]; rfl
    change (if x k = 2 ∧ ((stdSimplex.δ (0 : Fin 2)).app (op ⦋d⦌) y) k = 1 then (1 : Fin 2) else 0) =
      if x k = 2 then 1 else 0
    rw [hy]; simp
  · simp

/-- The lifted non-identity 1-simplex `section000 → section001` inside
`markedCartesianSections prodProj2 {δ 2}`. -/
def markedEdge000To001 :
    (Δ[1] : SSet.{u}) ⟶ (markedCartesianSections prodProj2.{u} {stdSimplex.δ (2 : Fin 3)} : SSet.{u}) :=
  Subcomplex.lift edge000To001.{u} (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
    have hv : SSet.yonedaEquiv.symm v = stdSimplex.δ (0 : Fin 2) ∨
        SSet.yonedaEquiv.symm v = stdSimplex.δ (1 : Fin 2) := by
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (stdSimplex.obj₀Equiv v) with h | h
      · right
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.obj₀Equiv.injective
        rw [Equiv.apply_symm_apply, h]; rfl
      · left
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.obj₀Equiv.injective
        rw [Equiv.apply_symm_apply, h]; rfl
    have happ : edge000To001.{u}.app (op ⦋0⦌) v =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ edge000To001.{u}) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [happ]
    rcases hv with hv | hv
    · rw [hv, edge000To001_tgt, Equiv.apply_symm_apply]
      exact (mem_fullSubcategory_obj_zero _ _).1 section001_mem_markedCartesianSections
    · rw [hv, edge000To001_src, Equiv.apply_symm_apply]
      exact (mem_fullSubcategory_obj_zero _ _).1 section000_mem_markedCartesianSections)

/-- `markedEdge000To001` has distinct evaluations at vertex `2` (moving coordinate `0 → 1`), so it
is a genuinely non-identity transformation in `markedCartesianSections prodProj2 {δ 2}`. -/
theorem markedEdge000To001_eval2_distinct :
    stdSimplex.δ (1 : Fin 2) ≫ markedEdge000To001.{u} ≫
        markedCartesianSectionsEvaluation prodProj2.{u} {stdSimplex.δ (2 : Fin 3)}
          (stdSimplex.obj₀Equiv.symm 2) ≠
      stdSimplex.δ (0 : Fin 2) ≫ markedEdge000To001.{u} ≫
        markedCartesianSectionsEvaluation prodProj2.{u} {stdSimplex.δ (2 : Fin 3)}
          (stdSimplex.obj₀Equiv.symm 2) := by
  intro h
  have h1 : SSet.yonedaEquiv.symm (sectionOfMap g000.{u}) ≫
      sectionVertexEvaluation prodProj2.{u} (𝟙 Δ[2]) (stdSimplex.obj₀Equiv.symm 2) =
      SSet.yonedaEquiv.symm (sectionOfMap g001.{u}) ≫
      sectionVertexEvaluation prodProj2.{u} (𝟙 Δ[2]) (stdSimplex.obj₀Equiv.symm 2) := by
    rw [← edge000To001_src, ← edge000To001_tgt]
    simpa only [markedEdge000To001, markedCartesianSectionsEvaluation, ← Category.assoc,
      Subcomplex.lift_ι] using h
  have h2 := congrArg (fun k ↦ (sectionSpaceHomEquiv prodProj2.{u}
    (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 2)) (Δ[0] : SSet.{u}) k).val ≫
    fst (Δ[1] : SSet.{u}) Δ[2]) h1
  rw [sectionVertexEvaluation, sectionSpaceHomEquiv_restrictTo,
    sectionSpaceHomEquiv_restrictTo] at h2
  simp only [sectionOfMap, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Category.assoc,
    CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.whiskerRight_fst_assoc] at h2
  have h3 := congrArg (fun k : (Δ[0] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
    SSet.yonedaEquiv (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})) ≫ k) 0) h2
  have hL : (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})) ≫
      fst (Δ[0] : SSet.{u}) Δ[0] ≫ SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 2) ≫ g000.{u}) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    simp [g000, SSet.comp_const]
  have hR : SSet.yonedaEquiv (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})) ≫
      fst (Δ[0] : SSet.{u}) Δ[0] ≫ SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 2) ≫ g001.{u}) 0 =
      1 := by
    rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    rfl
  rw [hL, hR] at h3
  exact absurd h3 (by decide)

/-- `markedEdge000To001` has equal evaluations at vertex `0` (stationary at `0`). -/
theorem markedEdge000To001_eval0_eq :
    stdSimplex.δ (1 : Fin 2) ≫ markedEdge000To001.{u} ≫
        markedCartesianSectionsEvaluation prodProj2.{u} {stdSimplex.δ (2 : Fin 3)}
          (stdSimplex.obj₀Equiv.symm 0) =
      stdSimplex.δ (0 : Fin 2) ≫ markedEdge000To001.{u} ≫
        markedCartesianSectionsEvaluation prodProj2.{u} {stdSimplex.δ (2 : Fin 3)}
          (stdSimplex.obj₀Equiv.symm 0) := by
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ markedEdge000To001.{u} ≫
      markedCartesianSectionsEvaluation prodProj2.{u} {stdSimplex.δ (2 : Fin 3)}
        (stdSimplex.obj₀Equiv.symm 0) =
      SSet.yonedaEquiv.symm (sectionOfMap g000.{u}) ≫
        sectionVertexEvaluation prodProj2.{u} (𝟙 Δ[2]) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← edge000To001_src]
    simp only [markedEdge000To001, markedCartesianSectionsEvaluation, ← Category.assoc,
      Subcomplex.lift_ι]
  have h2 : stdSimplex.δ (0 : Fin 2) ≫ markedEdge000To001.{u} ≫
      markedCartesianSectionsEvaluation prodProj2.{u} {stdSimplex.δ (2 : Fin 3)}
        (stdSimplex.obj₀Equiv.symm 0) =
      SSet.yonedaEquiv.symm (sectionOfMap g001.{u}) ≫
        sectionVertexEvaluation prodProj2.{u} (𝟙 Δ[2]) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← edge000To001_tgt]
    simp only [markedEdge000To001, markedCartesianSectionsEvaluation, ← Category.assoc,
      Subcomplex.lift_ι]
  rw [h1, h2]
  apply (sectionSpaceHomEquiv prodProj2.{u}
    (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) (Δ[0] : SSet.{u})).injective
  apply Subtype.ext
  rw [sectionVertexEvaluation, sectionSpaceHomEquiv_restrictTo,
    sectionSpaceHomEquiv_restrictTo]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [sectionOfMap, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Category.assoc,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.whiskerRight_fst_assoc]
    congr 1
  · simp only [sectionOfMap, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Category.assoc,
      CartesianMonoidalCategory.lift_snd]

/-- Under opposition, `opEdgeMap (δ 2)` (`0 → 1` reversed) becomes `δ 0` (`1 → 2`), strictly
distinct from `δ 2`. -/
theorem opEdgeMap_delta_two_eq_delta_zero :
    opEdgeMap (stdSimplex.δ.{u} (2 : Fin 3)) ≫ (stdSimplex.opIso.{u} ⦋2⦌).hom =
      stdSimplex.δ.{u} (0 : Fin 3) := by
  have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
    (SimplexCategory.δ (0 : Fin 3))
  rw [SimplexCategory.rev_map_δ] at h
  change stdSimplex.δ (0 : Fin 3) ≫ (stdSimplex.opIso.{u} ⦋2⦌).inv =
    (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ (2 : Fin 3)) at h
  rw [opEdgeMap, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem delta_zero_ne_delta_two :
    (stdSimplex.δ.{u} (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≠ stdSimplex.δ (2 : Fin 3) := by
  intro h
  have h0 := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[2] ↦ SSet.yonedaEquiv f 0) h
  exact absurd h0 (by decide)

/-- `markedCartesianSectionsOpIso` and `markedCartesianSectionsEvaluation_op_comm` instantiated on
the moving marked example `prodProj2` with `E = {δ 2}` at vertex `2`. -/
theorem example_markedCartesianSectionsEvaluation_op_comm :
    opFunctor.map (markedCartesianSectionsEvaluation prodProj2.{u} {stdSimplex.δ (2 : Fin 3)}
        (stdSimplex.obj₀Equiv.symm 2)) ≫
      (vertexSectionsOpIso prodProj2.{u} (stdSimplex.obj₀Equiv.symm 2)).hom =
    (markedCartesianSectionsOpIso prodProj2.{u} {stdSimplex.δ (2 : Fin 3)}).hom ≫
      edgeCocartesianSectionsEvaluation (opFunctor.map prodProj2.{u})
        (opEdgeMap '' {stdSimplex.δ (2 : Fin 3)})
        (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 2)) :=
  markedCartesianSectionsEvaluation_op_comm prodProj2.{u} {stdSimplex.δ (2 : Fin 3)}
    (stdSimplex.obj₀Equiv.symm 2)

/-! ### 3. Concrete `u = 0` refutation witness for printed non-replete HTT Remark 5.4.7.14 -/

/-- **Counterexample witness (Hub #3700 / HTT Remark 5.4.7.14).** Every hypothesis of the literal
printed Cartesian dual of HTT Proposition 5.4.7.11 holds at `u = 0`, `coskZero (Fin 2)` lies in
`C`, and the conclusion `markedCartesianSections p ∅ ∈ C` fails. -/
theorem example_counterexample :
    DoubleExponentialObj twoPoints.{0} ∧
    (∀ {K : SSet.{2}} (q : K ⟶ (doubleExponentialSubcategory.{0} : SSet.{2})),
      ∃ g : simplicialLeftCone K ⟶ (doubleExponentialSubcategory.{0} : SSet.{2}),
        simplicialLeftConeDiagram.app K ≫ g = q ∧ IsLimitDiagram g) ∧
    (∀ {K : SSet.{2}} (g : simplicialLeftCone K ⟶ (doubleExponentialSubcategory.{0} : SSet.{2})),
      IsLimitDiagram (g ≫ doubleExponentialSubcategory.{0}.ι)) ∧
    (∀ X : SSet.{1}, DoubleExponentialObj X →
      DoubleExponentialObj ((ihom (Δ[1] : SSet.{1})).obj X)) ∧
    categoricalFibrations counterexampleProjection.{0} ∧
    IsCartesianFibration counterexampleProjection.{0} ∧
    IsLocallyCartesianFibration counterexampleProjection.{0} ∧
    (∀ s, DoubleExponentialObj (vertexSections counterexampleProjection.{0} s)) ∧
    ¬ DoubleExponentialObj
      (markedCartesianSections counterexampleProjection.{0} ∅ : SSet.{1}) :=
  ⟨doubleExponentialObj_twoPoints,
    fun q ↦ exists_isLimitDiagram_doubleExponentialSubcategory q,
    fun g ↦ isLimitDiagram_comp_doubleExponentialSubcategory_ι g,
    fun _ hX ↦ doubleExponentialObj_ihom hX,
    categoricalFibrations_counterexampleProjection,
    isCartesianFibration_counterexampleProjection,
    isLocallyCartesianFibration_counterexampleProjection,
    doubleExponentialObj_vertexSections,
    not_doubleExponentialObj_markedCartesianSections⟩

/-- The literal printed non-replete Remark 5.4.7.14 fails at `u = 0`. -/
theorem example_not_printed : ¬ PrintedLocallyCartesianSectionsStatement.{0} :=
  not_printedLocallyCartesianSectionsStatement

end

end HigherToposTheory.Examples.CartesianSectionLimitCriteria
