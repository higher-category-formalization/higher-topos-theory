module

import HigherToposTheory.Chapter3.RelativeNerveMixedHoms

open CategoryTheory Opposite SSet
open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.MixedPathQuotient (pt tip pathPrefix mem_prefix)
open scoped Simplicial

namespace RelativeNerveMixedHomsExamples

noncomputable section

private abbrev i : Fin 3 := Fin.last 2

private def fullPath : pt.{0} i.rev ⟶ tip 2 :=
  SimplicialThickening.Path.Icc (Fin.le_last (n := 3) i.rev.castSucc)

private def p : (MixedHom.{0} i) _⦋0⦌ := ComposableArrows.mk₀ fullPath

-- A path starting at the original vertex 2 visits vertex 0 before the apex.
-- Its weight is the smallest visited original vertex, which is 0.
private theorem selectsZero : (opObjEquiv ((mixedHomWeight i).app (op ⦋0⦌) p)) 0 = 0 := by
  rw [mixedHomWeight_vertex]
  have h : (subdivisionMaximum 2 (pathPrefix fullPath)).down = Fin.last 2 := by
    apply le_antisymm (Fin.le_last _)
    have hp : ULift.up (Fin.last 2).castSucc ∈ fullPath.I := by
      rw [fullPath, SimplicialThickening.Path.Icc_I]
      exact ⟨by decide, Fin.le_last _⟩
    exact Finset.le_max' _ _ ((mem_prefix fullPath (Fin.last 2)).2 hp)
  change (subdivisionMaximum 2 (pathPrefix fullPath)).down.rev = 0
  rw [h]
  rfl

-- The degeneracy identifies original vertices 0 and 1. The actual reindexed
-- mixed path still selects the image of the original minimum.
example :
    (opObjEquiv ((mixedHomWeight ((SimplexCategory.σ (0 : Fin 2)).toOrderHom i)).app (op ⦋0⦌)
      ((mixedHomReindex (SimplexCategory.σ (0 : Fin 2)) i).app (op ⦋0⦌) p))) 0 = 0 := by
  let a := SimplexCategory.σ (0 : Fin 2)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (mixedHomWeight_naturality a i) (op ⦋0⦌)) p
  have e := congrArg (fun x : (Δ[1] : SSet.{0}).op _⦋0⦌ ↦ (opObjEquiv x) 0) h
  change _ = a.toOrderHom ((opObjEquiv ((mixedHomWeight i).app (op ⦋0⦌) p)) 0) at e
  exact e.trans ((congrArg a.toOrderHom selectsZero).trans rfl)

end

end RelativeNerveMixedHomsExamples
