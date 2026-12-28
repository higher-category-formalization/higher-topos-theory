module

public import HigherToposTheory.Chapter7.WielandResolutionCriterion
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Compatible vertices in a simplicial tower

For the tower in HTT Warning 7.2.2.31, the successor equations give a cone
from the standard zero-simplex. Its lift supplies the basepoint of the limit.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

/-- A compatible family of stage vertices lifts to any limiting cone. -/
theorem exists_limit_vertex {F : ℕᵒᵖ ⥤ SSet.{0}} (c : Cone F) (hc : IsLimit c)
    (x : ∀ s : ℕ, F.obj (op s) _⦋0⦌)
    (h : ∀ s, (F.map (homOfLE (Nat.le_succ s)).op).app _ (x (s + 1)) = x s) :
    ∃ y : c.pt _⦋0⦌, ∀ s, stagePoint c y s = x s := by
  let d : Cone F :=
    { pt := Δ[0]
      π := NatTrans.ofOpSequence (fun s => SSet.yonedaEquiv.symm (x s)) (fun s => by
        exact (Category.id_comp (SSet.yonedaEquiv.symm (x s))).trans
          ((SSet.yonedaEquiv_symm_comp (x (s + 1)) (F.map (homOfLE (Nat.le_succ s)).op)).trans
            (congrArg SSet.yonedaEquiv.symm (h s))).symm) }
  refine ⟨SSet.yonedaEquiv (hc.lift d), fun s => ?_⟩
  exact (congrArg SSet.yonedaEquiv (hc.fac d (op s))).trans
    (SSet.yonedaEquiv.apply_symm_apply (x s))

end HigherToposTheory.WielandTower
