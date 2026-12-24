module

public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import HigherToposTheory.Chapter2.JoyalNotRightProper
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.TruncatedMorphisms
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-! A moving instance of HTT Proposition 5.4.7.11.

The subcategory `C ⊆ Ĉat∞` is the whole of `Ĉat∞`: all quasicategories and all functors.
It satisfies the strict limit conditions (products, pullbacks along categorical fibrations,
towers of categorical fibrations), conditions (b) and (c), and repleteness.

The fibration is the target evaluation `p : Fun(Δ¹, Δ¹) ⟶ Δ¹`. It is a coCartesian fibration
over the nondegenerate edge, and its fibers vary: over `0` the only arrow is the identity,
over `1` there are two arrows. The proposition shows that, for every set `E` of edges,
the sections carrying `E` to coCartesian edges form a quasicategory. -/

public section

open CategoryTheory Limits SSet MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

namespace HigherToposTheory.Examples.LimitClosedSectionCategories

noncomputable section

universe u

/-- A `u`-small product of quasicategories is a quasicategory. -/
theorem quasicategory_of_isLimit_fan {I : Type u} {D : I → SSet.{u}} {c : Fan D}
    (hc : IsLimit c) (hD : ∀ i, (D i).Quasicategory) : c.pt.Quasicategory := by
  constructor
  intro n i σ₀ h0 hn
  choose σ hσ using fun j ↦ (hD j).hornFilling' (σ₀ ≫ c.proj j) h0 hn
  refine ⟨Fan.IsLimit.lift hc σ, Fan.IsLimit.hom_ext hc _ _ fun j ↦ ?_⟩
  rw [hσ j, Category.assoc, Fan.IsLimit.fac]

/-- A limit of a tower of categorical fibrations between quasicategories is a quasicategory.
The projection to stage zero is an inner fibration: it inherits the right lifting property
against inner horn inclusions from the transition maps (dual of lifting for sequential
compositions; the same argument as `SSet.quasicategory_of_isoFibrationTower` in the pinned
`lean-formalizations`, whose module is not imported by the Book). -/
theorem quasicategory_of_isLimit_tower {F : ℕᵒᵖ ⥤ SSet.{u}} {c : Cone F} (hc : IsLimit c)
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
  tower hc hF hfib _ := by
    exact ⟨quasicategory_of_isLimit_tower hc (hF 0) hfib, fun _ ↦ trivial, fun _ _ ↦ by simp⟩
  obj_arrow h := by
    let := h
    infer_instance
  mor_arrow_iff _ _ _ := by simp

/-- The target evaluation `Fun(Δ¹, Δ¹) ⟶ Δ¹`. Its fiber over `0` is a point and its fiber
over `1` is `Δ¹`. -/
abbrev targetEvaluation : (ihom (Δ[1] : SSet.{u})).obj Δ[1] ⟶ Δ[1] :=
  LeanFormalizations.Quasicategories.arrowEndpoint (Δ[1] : SSet.{u}) 1

theorem isCocartesianFibration_targetEvaluation :
    IsCocartesianFibration targetEvaluation.{u} :=
  isCocartesianFibration_arrowEndpoint_one _

theorem categoricalFibrations_targetEvaluation : categoricalFibrations targetEvaluation.{u} :=
  categoricalFibrations_stdSimplex_of_quasicategory _

theorem isLocallyCocartesianFibration_targetEvaluation :
    IsLocallyCocartesianFibration targetEvaluation.{u} := by
  have hp := isCocartesianFibration_targetEvaluation.{u}
  refine ⟨((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp).1, fun e ↦ ?_⟩
  exact (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
      (IsPullback.of_hasPullback _ e) ((isCocartesianFibration_iff_shared _).1 hp))

/-- **HTT Proposition 5.4.7.11 in `Ĉat∞`**, for the target evaluation `Fun(Δ¹, Δ¹) ⟶ Δ¹`:
for every set `E` of edges of `Δ¹`, the sections carrying the edges of `E` to coCartesian
edges form a quasicategory. -/
theorem quasicategory_edgeCocartesianSections_targetEvaluation
    (E : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1])) :
    (edgeCocartesianSections targetEvaluation.{u} E : SSet.{u}).Quasicategory := by
  have hp := isLocallyCocartesianFibration_targetEvaluation.{u}
  let : InnerFibration targetEvaluation.{u} := hp.innerFibration
  exact (locallyCocartesianSectionsStatement.{u, u} allQuasicategories targetEvaluation
    (fun _ ↦ inferInstance) categoricalFibrations_targetEvaluation hp
    (fun s ↦ PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _)
    (fun _ _ _ ↦ trivial) E).1

/-- The case `E = {𝟙 Δ¹}`: the sections carrying the nondegenerate edge to a coCartesian
edge. -/
theorem quasicategory_edgeCocartesianSections_targetEvaluation_identity :
    (edgeCocartesianSections targetEvaluation.{u} {𝟙 (Δ[1] : SSet.{u})} : SSet.{u}).Quasicategory :=
  quasicategory_edgeCocartesianSections_targetEvaluation _

end

end HigherToposTheory.Examples.LimitClosedSectionCategories
