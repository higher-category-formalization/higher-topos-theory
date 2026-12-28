module

public import HigherToposTheory.Chapter7.WielandStageCoordinates
import all HigherToposTheory.Chapter7.WielandStageCoordinates
public import HigherToposTheory.Chapter7.WielandPointNatural

/-!
# Pullback of compatible stage coordinates

Pointed precomposition acts on every visible coordinate, including degree
zero at the cutoff. A square starting below the cutoff vanishes on both
sides, even if its target is visible.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

private theorem map_regrade {A B : SquareAction} (g : A.Hom B) {n m : ℕ}
    (e : n = m) (v : A.grade n) :
    g.map m (Eq.rec (motive := fun k _ => A.grade k) v e) =
      Eq.rec (motive := fun k _ => B.grade k) (g.map n v) e := by
  subst m
  rfl

/-- Apply a morphism of square actions in the unshifted degree wherever visible. -/
@[expose] noncomputable def shiftedActionHom {A B : SquareAction} (g : A.Hom B) (u : ℕ) :
    (shiftedAction A u).Hom (shiftedAction B u) where
  map k :=
    { toFun := fun v h => g.map (k - u) (v h)
      map_add' := fun v w => funext fun h => map_add (g.map (k - u)) (v h) (w h)
      map_smul' := fun c v => funext fun h => map_smul (g.map (k - u)) c (v h) }
  comm_sq i k v := by
    rcases lt_or_ge k u with hk | hk
    · rw [shiftedAction_sq_low _ _ _ _ _ hk, shiftedAction_sq_low _ _ _ _ _ hk, map_zero]
    · funext h
      change g.map (k + i - u) (((shiftedAction A u).sq i k v) h) = _
      rw [shiftedAction_sq _ _ _ _ _ hk h, shiftedAction_sq _ _ _ _ _ hk h,
        map_regrade, g.comm_sq]
      rfl

variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} {M : UnstableModule} {s t : ℕ}
  {p : Y ⟶ gem (generatorDegree M (s + 1) (s + t))} {hp : p.app _ y = gemPoint _}

/-- Pulling back a pointed stage map preserves its chosen vertex. -/
theorem stagePull_point (f : PMap x y) (h : p.app _ y = gemPoint _) :
    (f.map ≫ p).app _ x = gemPoint _ := by
  have hf : f.map.app _ x = y := by
    simpa using f.map_eq_of_mem x (Subcomplex.mem_ofSimplex_obj x)
  exact (congrArg (p.app _) hf).trans h

/-- Stage coordinates are natural under pointed precomposition in every grade. -/
theorem stageCoord_pull (f : PMap x y) (h : p.app _ y = gemPoint _)
    (k : ℕ) (v : (syzygy M (s + 1)).grade k) :
    stageCoord M s t x (f.map ≫ p) (stagePull_point f h) k v =
      (shiftedActionHom (pointedPullHom f) (s + t)).map k (stageCoord M s t y p h k v) := by
  funext _
  rfl

/-- Compatibility on the entire source persists along any pointed simplicial map. -/
theorem StageCompatible.pull (h : StageCompatible M s t y p hp) (f : PMap x y) :
    StageCompatible M s t x (f.map ≫ p) (stagePull_point f hp) := by
  constructor
  · intro k a b
    rw [stageCoord_pull f hp, stageCoord_pull f hp, stageCoord_pull f hp, h.1]
    exact map_add ((shiftedActionHom (pointedPullHom f) (s + t)).map k) _ _
  · intro i k a
    rw [stageCoord_pull f hp, stageCoord_pull f hp, h.2]
    exact (shiftedActionHom (pointedPullHom f) (s + t)).comm_sq i k _

end HigherToposTheory.WielandTower
