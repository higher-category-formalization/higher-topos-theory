module

public import HigherToposTheory.Chapter1.InverseKanHomotopyInvariance
public import HigherToposTheory.Chapter3.MarkedSequentialLimitProjection
public import Mathlib.CategoryTheory.Functor.OfSequence

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A sequential Kan resolution has fibrant stages, fibration predecessor
maps, and a natural objectwise trivial cofibration from the input tower. -/
structure SequentialKanResolution (F : ℕᵒᵖ ⥤ SSet.{u}) where
  tower : ℕᵒᵖ ⥤ SSet.{u}
  inclusion : F ⟶ tower
  isAnodyne : ∀ n : ℕ, SSet.anodyneExtensions (inclusion.app (op n))
  firstKan : (tower.obj (op 0)).KanComplex
  transitionFibration : ∀ n, Fibration (sequentialPredecessorMap tower n)

private structure SequentialResolutionStage (X : SSet.{u}) where
  obj : SSet.{u}
  inclusion : X ⟶ obj
  isAnodyne : SSet.anodyneExtensions inclusion

private def resolutionStages (F : ℕᵒᵖ ⥤ SSet.{u}) :
    ∀ n : ℕ, SequentialResolutionStage (F.obj (op n)) :=
  Nat.rec
    (let h := factorizationData SSet.modelCategoryQuillen.J.rlp.llp SSet.modelCategoryQuillen.J.rlp (terminal.from (F.obj (op 0)))
     ⟨h.Z, h.i, h.hi⟩)
    (fun n a ↦
      let h := factorizationData SSet.modelCategoryQuillen.J.rlp.llp SSet.modelCategoryQuillen.J.rlp
        (sequentialPredecessorMap F n ≫ a.inclusion)
      ⟨h.Z, h.i, h.hi⟩)

private abbrev resolutionStageTransition (F : ℕᵒᵖ ⥤ SSet.{u}) (n : ℕ) :=
  factorizationData SSet.modelCategoryQuillen.J.rlp.llp SSet.modelCategoryQuillen.J.rlp
    (sequentialPredecessorMap F n ≫ (resolutionStages F n).inclusion)

private abbrev resolutionTower (F : ℕᵒᵖ ⥤ SSet.{u}) :=
  Functor.ofOpSequence (X := fun n ↦ (resolutionStages F n).obj)
    (fun n ↦ (resolutionStageTransition F n).p)

/-- Factor each stage's map to the previously resolved stage. -/
def SequentialKanResolution.choose (F : ℕᵒᵖ ⥤ SSet.{u}) :
    SequentialKanResolution F where
  tower := resolutionTower F
  inclusion := NatTrans.ofOpSequence (fun n ↦ (resolutionStages F n).inclusion) (fun n ↦ by
    change _ = (resolutionStages F (n + 1)).inclusion ≫
      (resolutionTower F).map (homOfLE (n.le_add_right 1)).op
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact (resolutionStageTransition F n).fac.symm)
  isAnodyne n := (resolutionStages F n).isAnodyne
  firstKan := by
    let h := factorizationData SSet.modelCategoryQuillen.J.rlp.llp SSet.modelCategoryQuillen.J.rlp (terminal.from (F.obj (op 0)))
    change h.Z.KanComplex
    let : Fibration h.p := (SSet.modelCategoryQuillen.fibration_iff _).2 h.hp
    exact (isFibrant_iff_of_isTerminal h.p terminalIsTerminal).2 ‹Fibration h.p›
  transitionFibration n := by
    change Fibration ((resolutionTower F).map (homOfLE (n.le_add_right 1)).op)
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact (SSet.modelCategoryQuillen.fibration_iff _).2 (resolutionStageTransition F n).hp

variable {F G : ℕᵒᵖ ⥤ SSet.{u}}

private theorem exists_sequentialKanResolution_extension (R : SequentialKanResolution F)
    (f : F ⟶ G) (h₀ : (G.obj (op 0)).KanComplex)
    (hG : ∀ n, Fibration (sequentialPredecessorMap G n)) :
    ∃ g : R.tower ⟶ G, R.inclusion ≫ g = f := by
  let D (n : ℕ) := {a : R.tower.obj (op n) ⟶ G.obj (op n) //
    R.inclusion.app (op n) ≫ a = f.app (op n)}
  have hfirst : Nonempty (D 0) := by
    let p := terminal.from (G.obj (op 0))
    have hp : fibrations _ p := (fibration_iff _).1 h₀
    have hLift : HasLiftingProperty (R.inclusion.app (op 0)) p :=
      (R.isAnodyne 0) p hp
    have h : CommSq (f.app (op 0)) (R.inclusion.app (op 0)) p
        (terminal.from (R.tower.obj (op 0))) := ⟨terminal.hom_ext _ _⟩
    obtain ⟨l⟩ := (hLift.sq_hasLift h).exists_lift
    exact ⟨⟨l.l, l.fac_left⟩⟩
  have hstep (n : ℕ) (a : D n) : ∃ b : D (n + 1),
      b.val ≫ sequentialPredecessorMap G n = sequentialPredecessorMap R.tower n ≫ a.val := by
    let p := sequentialPredecessorMap G n
    have hp : fibrations _ p := (fibration_iff _).1 (hG n)
    have hLift : HasLiftingProperty (R.inclusion.app (op (n + 1))) p :=
      (R.isAnodyne (n + 1)) p hp
    have h : CommSq (f.app (op (n + 1))) (R.inclusion.app (op (n + 1))) p
        (sequentialPredecessorMap R.tower n ≫ a.val) := by
      constructor
      rw [← Category.assoc, ← R.inclusion.naturality, Category.assoc, a.property]
      exact (f.naturality _).symm
    obtain ⟨l⟩ := (hLift.sq_hasLift h).exists_lift
    exact ⟨⟨l.l, l.fac_left⟩, l.fac_right⟩
  let d : ∀ n, D n := Nat.rec (Classical.choice hfirst) (fun n a ↦ (hstep n a).choose)
  let g := NatTrans.ofOpSequence (fun n ↦ (d n).val) (fun n ↦ (hstep n (d n)).choose_spec.symm)
  refine ⟨g, ?_⟩
  apply NatTrans.ext
  funext n
  exact (d n.unop).property

/-- Extend a natural transformation along the trivial-cofibration inclusion
of a sequential Kan resolution. The lift agrees at every original stage. -/
theorem SequentialKanResolution.exists_extension (R : SequentialKanResolution F)
    (f : F ⟶ G) (h₀ : (G.obj (op 0)).KanComplex)
    (hG : ∀ n, Fibration (sequentialPredecessorMap G n)) :
    ∃ g : R.tower ⟶ G, R.inclusion ≫ g = f :=
  exists_sequentialKanResolution_extension R f h₀ hG

end
end HigherToposTheory
