module

public import HigherToposTheory.Chapter7.WielandUnitDescentFree
public import HigherToposTheory.Chapter7.WielandEvaluatedFamily

/-!
# Pointed evaluation at both shifts

For HTT Warning 7.2.2.31, choose the coordinates used for unit descent so
that the lower product map can also serve as input to the next differential.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

variable {X Y : SSet.{0}} {ι κ : Type} {x : X _⦋0⦌} {d : ι → ℕ} {t : ℕ}
    {p : X ⟶ gem (fun i => d i - t)} {hp : p.app _ x = gemPoint _}
    {A : PointEvaluation x d t} (h : ReadsPoint x d t p hp A)

include h in
/-- The two pointed inputs may have different sources. Each coordinate pair
witnesses both evaluations and descent along the loop unit. -/
theorem ReadsPoint.pairedCoordinates {y : Y _⦋0⦌}
    {p' : Y ⟶ gem (fun i => d i - (t + 1))} {hp' : p'.app _ y = gemPoint _}
    {A' : PointEvaluation y d (t + 1)} (h' : ReadsPoint y d (t + 1) p' hp' A')
    (e : κ → ℕ) (v : ∀ j, (freeOn d).grade (e j)) :
    ∃ (q : ∀ j, gem (fun i => d i - t) ⟶ EM (e j - t))
      (r : ∀ j, gem (fun i => d i - (t + 1)) ⟶ EM (e j - (t + 1))),
      (∀ j, RealizesAt x d t p hp A (e j) (v j) (q j)) ∧
      (∀ j, RealizesAt y d (t + 1) p' hp' A' (e j) (v j) (r j)) ∧
      MatrixAction d e t v (gemLift _ q) ∧ MatrixAction d e (t + 1) v (gemLift _ r) ∧
      ∀ j, UnitDescent d t (e j) (q j) (r j) := by
  choose q r hq hr hd using fun j => h.realizesAt_unit_pair h' (e j) (v j)
  exact ⟨q, r, hq, hr, matrixAction_gemLift d e t v q (fun j => (hq j).toRealizes),
    matrixAction_gemLift d e (t + 1) v r (fun j => (hr j).toRealizes), hd⟩

include h in
/-- For the identity lower input, the descended family reads the evaluation
precomposed with the free module map on the whole lower product. -/
theorem ReadsPoint.pairedFamily
    {A' : PointEvaluation (gemPoint (fun i => d i - (t + 1))) d (t + 1)}
    (h' : ReadsPoint (gemPoint (fun i => d i - (t + 1))) d (t + 1) (𝟙 _) rfl A')
    (e : κ → ℕ) (L : (freeOn e).Hom (freeOn d)) :
    ∃ (q : ∀ j, gem (fun i => d i - t) ⟶ EM (e j - t))
      (r : ∀ j, gem (fun i => d i - (t + 1)) ⟶ EM (e j - (t + 1))),
      (∀ j, RealizesAt x d t p hp A (e j) (L.map (e j) (freeGen e j)) (q j)) ∧
      MatrixAction d e t (fun j => L.map (e j) (freeGen e j)) (gemLift _ q) ∧
      ∃ hb : MatrixAction d e (t + 1) (fun j => L.map (e j) (freeGen e j)) (gemLift _ r),
        (∀ j, UnitDescent d t (e j) (q j) (r j)) ∧
        ReadsPoint (gemPoint (fun i => d i - (t + 1))) e (t + 1) (gemLift _ r)
          hb.point (evalPrecomp L A') := by
  obtain ⟨q, r, hq, hr, hg, hb, hd⟩ :=
    h.pairedCoordinates h' e (fun j => L.map (e j) (freeGen e j))
  exact ⟨q, r, hq, hg, hb, hd, readsPoint_first d e (t + 1) A' L r hr hb.point⟩

end HigherToposTheory.WielandTower
