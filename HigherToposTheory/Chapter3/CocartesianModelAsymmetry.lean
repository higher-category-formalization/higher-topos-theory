module

public import HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint

/-!
# The Cartesian and coCartesian weak classes on the walking edge

[HTT Remark 3.1.3.9, p. 160](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=178).
The marked final endpoint inclusion is a Cartesian equivalence. Its opposite
fails the original flat mapping test into the naturally marked point over the
opposite endpoint. The actual coCartesian model constructed by opposition
therefore has a different weak class from the Cartesian model on this base.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (terminalHornIso terminalHornIso_hom_ι)
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The marked final endpoint inclusion into the walking edge over its
original edge base is Cartesian weak. Its actual opposite is detected as
noninvertible by the naturally marked Cartesian point fibration. -/
theorem lastHornInclusion_zero_cartesian_not_cocartesian :
    let I : SSet.{u} := Δ[1]
    let B := MarkedSSetOver.mk (stdSimplexFinalEdgeMarked 0) (𝟙 I)
    let A := Over.mk (lastHornInclusion 0 ≫ B.hom)
    let f : A ⟶ B := Over.homMk (lastHornInclusion 0) rfl
    IsCartesianEquivalence f ∧ ¬ cocartesianEquivalences I f := by
  let I : SSet.{u} := Δ[1]
  let B := MarkedSSetOver.mk (stdSimplexFinalEdgeMarked 0) (𝟙 I)
  let A := Over.mk (lastHornInclusion 0 ≫ B.hom)
  let f : A ⟶ B := Over.homMk (lastHornInclusion 0) rfl
  refine ⟨isCartesianEquivalence_of_markedAnodyne f (markedAnodyne_lastHornInclusion 0), ?_⟩
  intro h
  let F := oppositeOver I
  change IsCartesianEquivalence (F.map f) at h
  let p : (Δ[0] : SSet.{u}).op ⟶ I.op := SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2))
  obtain ⟨_, ⟨hFinal, _⟩, _⟩ := fibrationClasses_converses_fail.{u}
  have hp : IsCartesianFibration p :=
    ((isLeftFibration_iff_op_isRightFibration _).1 hFinal).isCartesianFibration
  let T := MarkedSSetOver.mk (natural p hp) p
  let pointTerminal : IsTerminal ((Δ[0] : SSet.{u}).op) :=
    stdSimplex.isTerminalObj₀.ofIso (stdSimplex.opIso ⦋0⦌).symm
  have hCart : SimplicialMap.IsCategoricalEquivalence (flatMapOverPrecomp (F.map f) T) := h p hp
  have hEndpoint : terminalHornIso.{u}.inv ≫ stdSimplex.δ (0 : Fin 2) =
      (lastHornInclusion.{u} 0).hom := by
    rw [← terminalHornIso_hom_ι, Iso.inv_hom_id_assoc]
    rfl
  let a : (F.obj A).left ⟶ T.left :=
    ⟨SSet.opFunctor.map terminalHornIso.inv, fun {e} _ ↦ by
      let z := SSet.yonedaEquiv (pointTerminal.from (Δ[0] : SSet.{u}))
      change (e ≫ SSet.opFunctor.map terminalHornIso.inv) ∈ (natural p hp).marked
      have hz : e ≫ SSet.opFunctor.map terminalHornIso.inv = SSet.const z :=
        pointTerminal.hom_ext _ _
      exact hz.symm ▸ (natural p hp).const_mem z⟩
  have ha : a ≫ T.hom = (F.obj A).hom := by
    apply MarkedSSet.hom_ext
    change SSet.opFunctor.map terminalHornIso.inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) =
      SSet.opFunctor.map ((lastHornInclusion 0).hom ≫ 𝟙 I) ≫ 𝟙 I.op
    rw [Category.comp_id, Category.comp_id, ← Functor.map_comp, hEndpoint]
  let q : (flat.obj (Δ[0] : SSet.{u})) ⊗ (F.obj A).left ⟶ T.left :=
    snd _ _ ≫ a
  have hq : q ≫ T.hom = snd _ _ ≫ (F.obj A).hom := by
    change (snd _ _ ≫ a) ≫ T.hom = _
    rw [Category.assoc, ha]
  let v : (flatMapOver (F.obj A) T : SSet.{u}) _⦋0⦌ :=
    SSet.yonedaEquiv ((flatMapOverEquiv Δ[0] (F.obj A) T).symm ⟨q, hq⟩)
  let : (mapHomotopyCategory (flatMapOverPrecomp (F.map f) T)).IsEquivalence :=
    hCart.isEquivalence_mapHomotopyCategory
  let x := (mapHomotopyCategory (flatMapOverPrecomp (F.map f) T)).objPreimage (HomotopyCategory.mk v)
  let b := (flatMapOverEquiv Δ[0] (F.obj B) T) (SSet.yonedaEquiv.symm (HomotopyCategory.objEquiv x))
  let pointSection : I.op ⟶ (Δ[0] : SSet.{u}) ⊗ I.op :=
    lift (stdSimplex.isTerminalObj₀.from I.op) (𝟙 I.op)
  have hb : b.val.hom ≫ p =
      snd (Δ[0] : SSet.{u}) I.op ≫ (SSet.opFunctor.map (𝟙 I) ≫ 𝟙 I.op) :=
    congrArg MarkedSSet.Hom.hom b.property
  have hs : pointSection ≫ b.val.hom ≫ p = 𝟙 I.op := by
    rw [hb, SSet.opFunctor.map_id I, Category.comp_id, Category.comp_id, lift_snd]
  let other : (Δ[0] : SSet.{u}).op ⟶ I.op := SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2))
  have ht : other ≫ pointSection ≫ b.val.hom = 𝟙 _ := pointTerminal.hom_ext _ _
  have he : other = p := by
    calc
      other = other ≫ (pointSection ≫ b.val.hom ≫ p) := by rw [hs, Category.comp_id]
      _ = p := by rw [← Category.assoc pointSection b.val.hom p, ← Category.assoc, ht, Category.id_comp]
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hv := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ I ↦
    stdSimplex.obj₀Equiv (SSet.yonedaEquiv g)) (SSet.opFunctor.map_injective he)
  exact (by decide : (0 : Fin 2) ≠ 1) hv

/-- The two actual weak-equivalence classes of Remark 3.1.3.9 already
differ over the standard edge. -/
theorem cartesianEquivalences_ne_cocartesianEquivalences_walkingEdge :
    cartesianEquivalences (Δ[1] : SSet.{u}) ≠ cocartesianEquivalences Δ[1] := by
  intro h
  obtain ⟨hf, hf'⟩ := lastHornInclusion_zero_cartesian_not_cocartesian.{u}
  exact hf' (by rw [← h]; exact hf)

end

end HigherToposTheory.MarkedSSet
