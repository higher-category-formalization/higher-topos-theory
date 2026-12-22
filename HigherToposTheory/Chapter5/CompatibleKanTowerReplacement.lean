module

public import HigherToposTheory.Chapter5.CompatibleKanFibrationReplacement
public import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
public import HigherToposTheory.Chapter1.GeometricKanComparison
import Mathlib.CategoryTheory.Functor.OfSequence

public section

open CategoryTheory Opposite HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

variable {J : Type v} [Category.{w} J]
variable (F : ℕᵒᵖ ⥤ (J ⥤ SSet.{u}))

private structure TowerReplacementStage (n : ℕ) where
  diagram : J ⥤ SSet.{u}
  comparison : F.obj (op n) ⟶ diagram
  kan : ∀ j, (diagram.obj j).KanComplex
  weak : ∀ j, simplicialGeometricWeakEquivalences (comparison.app j)

private structure TowerReplacementStep {n : ℕ} (W : TowerReplacementStage F n) where
  next : TowerReplacementStage F (n + 1)
  transition : next.diagram ⟶ W.diagram
  naturality : F.map (homOfLE (n.le_add_right 1)).op ≫ W.comparison =
    next.comparison ≫ transition
  fibration : ∀ j, Fibration (transition.app j)

variable (hF : ∀ n j, ((F.obj (op n)).obj j).KanComplex)

private def towerReplacementStep {n : ℕ} (W : TowerReplacementStage F n) :
    TowerReplacementStep F W :=
  Classical.choice (by
    let m := F.map (homOfLE (n.le_add_right 1)).op ≫ W.comparison
    obtain ⟨V, i, p, hfac, h⟩ :=
      exists_compatibleKanFibrationReplacement m (hF (n + 1)) W.kan
    exact ⟨⟨⟨V, i, fun j ↦ (h j).1, fun j ↦
      simplicialGeometricWeakEquivalences_of_homotopyInverse (h j).2.2.1⟩,
      p, hfac.symm, fun j ↦ (h j).2.2.2⟩⟩)

private def towerReplacementStage : ∀ n, TowerReplacementStage F n
  | 0 => ⟨F.obj (op 0), 𝟙 _, hF 0, fun _ ↦ simplicialGeometricWeakEquivalences.id_mem _⟩
  | n + 1 => (towerReplacementStep F hF (towerReplacementStage n)).next

/-- Replace an inverse tower of Kan-valued diagrams by a compatible inverse
tower whose transitions are Kan fibrations at every index. The comparison
is a natural transformation of the full original tower. -/
theorem exists_compatibleKanTowerReplacement (hF : ∀ n j, ((F.obj (op n)).obj j).KanComplex) :
    ∃ (G : ℕᵒᵖ ⥤ (J ⥤ SSet.{u})) (η : F ⟶ G),
      (∀ n j, ((G.obj (op n)).obj j).KanComplex) ∧
      (∀ (n : ℕ) j, Fibration ((G.map (homOfLE (Nat.le_add_right n 1)).op).app j)) ∧
      (∀ n j, simplicialGeometricWeakEquivalences ((η.app (op n)).app j)) := by
  let W := towerReplacementStage F hF
  let step (n : ℕ) := towerReplacementStep F hF (W n)
  let transition (n : ℕ) : (W (n + 1)).diagram ⟶ (W n).diagram := (step n).transition
  let G : ℕᵒᵖ ⥤ (J ⥤ SSet.{u}) := Functor.ofOpSequence (X := fun n ↦ (W n).diagram) transition
  have hG (n : ℕ) : G.map (homOfLE (Nat.le_add_right n 1)).op = transition n :=
    Functor.ofOpSequence_map_homOfLE_succ (X := fun n ↦ (W n).diagram) transition n
  let η : F ⟶ G := NatTrans.ofOpSequence (fun n ↦ (W n).comparison) (fun n ↦
    ((step n).naturality).trans (congrArg ((W (n + 1)).comparison ≫ ·) (hG n).symm))
  refine ⟨G, η, fun n ↦ (W n).kan, ?_, fun n ↦ (W n).weak⟩
  intro n j
  exact (congrArg (fun (m : (W (n + 1)).diagram ⟶ (W n).diagram) ↦
    Fibration (m.app j)) (hG n)).mpr ((step n).fibration j)

end

end HigherToposTheory
